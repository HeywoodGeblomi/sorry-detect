#!/usr/bin/env python3
"""Run the pinned checker on a pull-request head inside bubblewrap.

The trusted scripts stay outside the candidate directory. The host process
never execs ``lake``, ``lean``, or ``elan``: those names appear only after
``bwrap``'s ``--``. It does not open ``lakefile.toml`` or ``lakefile.lean``.
Candidate bytes it does read are ``lean-toolchain`` (a regular file, checked
against ``TOOLCHAIN_RE``) and ``.github/workflows/*.{yml,yaml}`` (parsed as
YAML by this process). The expression allowlist below is a literal in this
file. The running copy is the default-branch checkout. A pull request's copy
of this file is not consulted.

Credential environment variables are removed before ``bwrap`` starts.
"""
from __future__ import annotations

import base64
import collections.abc
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pin_checker
import sandbox_build

ROOT = Path(__file__).resolve().parent.parent
WORKFLOW = ROOT / ".github" / "workflows" / "integrity-gate.yml"
TRUSTED_WORKFLOW = ".github/workflows/integrity-gate.yml"
# Host-side use of the candidate toolchain string. Anything else is rejected
# before a sandbox starts. The pattern is a Lean release name, not a shell line.
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v4\.\d+\.\d+(?:-rc\d+)?$")
HOST_TOOLS = {"lake", "lean", "elan"}
OVERRIDE_ENVIRONMENT = "integrity-maintainer"
APP_CHECK_NAME = "integrity-gate"
PROTECTED_PREFIXES = (
    ".github/workflows/",
    ".github/actions/",
    "scripts/",
    "verdict/",
)
PROTECTED_FILES = {"scripts/integrity_gate.py"}

# Workflows on main whose job or workflow name is a GitHub expression, pinned
# by exact bytes. This dict is the allowlist. Do not load another copy from
# the candidate tree. trust-boundary-self-test.yml names one job
# "trusted pass: ${{ matrix.cert }}" with a fixed cert list that does not
# contain integrity-gate. A matrix cannot invent a job id; it can fill a
# check name only through that expression, and any other bytes drop the pin.
EXPRESSION_ALLOWLIST = {
    ".github/workflows/trust-boundary-self-test.yml": (
        "961e6a1d197db53739f8d8b3809ebc1039cc6d665f8f6865407d7113f22b9421"
    ),
}

DROPPED_ENV = {
    "GITHUB_TOKEN",
    "GH_TOKEN",
    "ACTIONS_RUNTIME_TOKEN",
    "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
    "ACTIONS_ID_TOKEN_REQUEST_URL",
    "APP_ID",
    "APP_PRIVATE_KEY",
}


class UniqueKeyLoader(yaml.SafeLoader):
    """Safe loader that refuses duplicate mapping keys and merge keys.

    PyYAML's safe_load keeps the last duplicate. GitHub's workflow parser
    does not document the same choice, so a duplicate is a failed parse.
    """


def _construct_unique_mapping(loader, node, deep=False):
    if not isinstance(node, yaml.MappingNode):
        raise yaml.constructor.ConstructorError(
            None, None, "expected a mapping", node.start_mark
        )
    mapping = {}
    for key_node, value_node in node.value:
        key = loader.construct_object(key_node, deep=deep)
        if key == "<<":
            raise yaml.constructor.ConstructorError(
                "while constructing a mapping",
                node.start_mark,
                "YAML merge keys are rejected",
                key_node.start_mark,
            )
        if not isinstance(key, collections.abc.Hashable):
            raise yaml.constructor.ConstructorError(
                "while constructing a mapping",
                node.start_mark,
                "mapping key is not hashable",
                key_node.start_mark,
            )
        if key in mapping:
            raise yaml.constructor.ConstructorError(
                "while constructing a mapping",
                node.start_mark,
                "duplicate key",
                key_node.start_mark,
            )
        mapping[key] = loader.construct_object(value_node, deep=deep)
    return mapping


UniqueKeyLoader.add_constructor(
    yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,
    _construct_unique_mapping,
)


def clean_env() -> dict:
    return {
        key: value
        for key, value in os.environ.items()
        if key not in DROPPED_ENV and not key.endswith("_TOKEN") and "SECRET" not in key
    }


def separated(checker: Path, candidate: Path) -> None:
    checker = checker.resolve()
    candidate = candidate.resolve()
    pin_checker.outside_candidate(checker, candidate)
    if checker == candidate or checker.is_relative_to(candidate):
        raise SystemExit(f"checker {checker} is inside the candidate tree {candidate}")


def workflow_failures(text: str) -> list[str]:
    failures = []
    if "pull_request_target:" not in text:
        failures.append("missing pull_request_target")
    for kind in ("opened", "synchronize", "reopened"):
        if kind not in text:
            failures.append(f"missing trigger type {kind}")
    if "github.event.pull_request.head.sha" not in text:
        failures.append("checkout does not use head.sha")
    if "head.ref" in text:
        failures.append("checkout uses head.ref")
    if text.count("persist-credentials: false") < 2:
        failures.append("both checkouts need persist-credentials: false")
    checker_at = text.find("path: checker")
    candidate_at = text.find("path: candidate")
    if checker_at < 0 or candidate_at < 0:
        failures.append("checker and candidate paths are required")
    elif checker_at > candidate_at:
        failures.append("trusted checker checkout must come before the pull request head")
    if "id-token" in text or "attestations:" in text:
        failures.append("the gate must not have id-token or attestations permission")
    if "integrity-gate:" not in text:
        failures.append("job name integrity-gate is missing")
    if "workflow_dispatch:" not in text:
        failures.append("missing workflow_dispatch")
    if OVERRIDE_ENVIRONMENT not in text:
        failures.append("missing integrity-maintainer environment")
    if "APP_ID" not in text or "APP_PRIVATE_KEY" not in text:
        failures.append("app secrets are not wired")
    if "pull-requests: read" not in text:
        failures.append("missing pull-requests: read")
    if "labels" in text:
        failures.append("override must not read labels")
    for line in text.splitlines():
        stripped = line.strip()
        if stripped == "pull_request:" or stripped.startswith("pull_request:"):
            failures.append("pull_request trigger is present")
        if stripped.startswith("run:") and "candidate/" in stripped and "checker/scripts" not in stripped:
            failures.append(f"run step executes a candidate path: {stripped}")
    if "github.event_name == 'pull_request'" in text:
        failures.append("a job is conditional on pull_request and can be skipped")
    # Host steps do not run lake, lean, or elan. The elan binary bootstrap is the
    # installer URL only: it is not given the candidate and does not install a toolchain.
    blocks = re.split(r"\n\s*- name:", text)
    for block in blocks:
        body = "\n".join(
            line for line in block.splitlines() if "run:" in line or line.startswith("          ")
        )
        if "elan-init.sh" in block:
            if "candidate" in block or "lean-toolchain" in block or "lake" in block:
                failures.append("elan bootstrap is given the candidate or a lakefile")
            continue
        for word in ("lake", "lean", "elan"):
            # `.elan/bin` is a path prefix, not an invocation.
            if re.search(rf"(^|[^A-Za-z0-9_./]){word}([^A-Za-z0-9_]|$)", body):
                failures.append(f"workflow run step mentions {word} outside bwrap")
    return failures


def read_toolchain(package: Path) -> str:
    """Plain byte read of lean-toolchain. Symlinks and lakefiles are not followed."""
    path = package / "lean-toolchain"
    if path.is_symlink() or not path.is_file():
        raise SystemExit("lean-toolchain must be a regular file inside the package")
    data = path.read_bytes()
    if b"\x00" in data:
        raise SystemExit("lean-toolchain is not plain text")
    try:
        text = data.decode("utf-8").strip()
    except UnicodeDecodeError:
        raise SystemExit("lean-toolchain is not UTF-8")
    if TOOLCHAIN_RE.fullmatch(text) is None:
        raise SystemExit(f"lean-toolchain is not an allowlisted toolchain name: {text!r}")
    return text


def reject_symlinks(candidate: Path, checker: Path) -> None:
    """Reject a symlink that escapes the candidate or points at the checker or spec."""
    candidate = candidate.resolve()
    checker = checker.resolve()
    spec = checker / "scripts" / "pin_checker.py"
    for dirpath, dirnames, filenames in os.walk(candidate, followlinks=False):
        for name in list(dirnames) + list(filenames):
            path = Path(dirpath) / name
            if not path.is_symlink():
                continue
            resolved = path.resolve(strict=False)
            escapes = not resolved.is_relative_to(candidate)
            hits_checker = resolved == checker or resolved.is_relative_to(checker)
            hits_spec = resolved == spec
            if escapes or hits_checker or hits_spec:
                raise SystemExit(f"symlink {path} resolves to {resolved}")


def run_bwrap(cmd: list[str]) -> subprocess.CompletedProcess:
    """The only host subprocess for the build. lake, lean, and elan are inner argv only."""
    if not cmd or Path(cmd[0]).name != "bwrap":
        raise SystemExit("refusing a host command that is not bwrap")
    if "--" not in cmd:
        raise SystemExit("bwrap argv has no inner command")
    if Path(cmd[0]).name in HOST_TOOLS:
        raise SystemExit("refusing to exec lake, lean, or elan on the host")
    return subprocess.run(
        cmd,
        env=clean_env(),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )


def toolchain_bin(toolchain: str) -> Path:
    ident = toolchain.replace("/", "--").replace(":", "---")
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    return home / "toolchains" / ident / "bin"


def _elan(args: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["elan", *args],
        env=clean_env(),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )


def install_toolchain(toolchain: str) -> subprocess.CompletedProcess:
    """Install an allowlisted toolchain on the host and select it.

    The name is argv, not a shell string. ``lake`` and ``lean`` still run
    only inside bwrap, which does not need to write ``~/.elan``.
    """
    if TOOLCHAIN_RE.fullmatch(toolchain) is None:
        raise SystemExit("refusing to install a toolchain that failed the allowlist")
    if not (toolchain_bin(toolchain) / "lean").is_file():
        installed = _elan(["toolchain", "install", toolchain])
        if installed.returncode != 0:
            return installed
    return _elan(["default", toolchain])


def install_pinned_toolchain(checker: Path, candidate: Path, package_rel: str) -> str:
    """Install the checker's toolchain. The candidate must name the same release."""
    separated(checker, candidate)
    trusted = read_toolchain((checker / package_rel).resolve())
    proposed = read_toolchain((candidate / package_rel).resolve())
    if proposed != trusted:
        raise SystemExit(
            f"candidate lean-toolchain {proposed!r} does not match the trusted checker {trusted!r}"
        )
    installed = install_toolchain(trusted)
    if installed.returncode != 0:
        detail = (installed.stderr or installed.stdout or "").strip()
        raise SystemExit(detail or "elan toolchain install failed")
    print(f"HOST_TOOLCHAIN {trusted}")
    return trusted


def sandboxed_build(checker: Path, candidate: Path, package_rel: str) -> dict:
    separated(checker, candidate)
    reject_symlinks(candidate, checker)
    package = (candidate / package_rel).resolve()
    pin = pin_checker.checker_digest(checker)
    if pin["missing"]:
        raise SystemExit("pinned checker is incomplete: " + ", ".join(pin["missing"]))
    toolchain = install_pinned_toolchain(checker, candidate, package_rel)
    lake = toolchain_bin(toolchain) / "lake"
    cmd = sandbox_build.bwrap_command(
        package,
        [str(lake), "build"],
        checker=checker / "scripts",
        spec=checker / "scripts" / "pin_checker.py",
    )
    sandbox_build.require_containment(cmd)
    scripts = str((checker / "scripts").resolve())
    if scripts not in cmd or cmd[cmd.index(scripts) - 1] != "--ro-bind":
        raise SystemExit("checker scripts are not a --ro-bind mount")
    try:
        rec = run_bwrap(cmd)
    finally:
        sandbox_build.finish_packages_guard()
    return {
        "cmd": cmd,
        "exit_code": rec.returncode,
        "stdout": rec.stdout,
        "stderr": rec.stderr,
        "checker_sha256": pin["sha256"],
    }


def load_workflow_documents(text: str) -> list:
    return [doc for doc in yaml.load_all(text, Loader=UniqueKeyLoader)]


def _name_violations(value, where: str, allow_expression: bool) -> list[str]:
    if not isinstance(value, str):
        return [f"{where} is not a plain string"]
    problems = []
    if "integrity-gate" in value.strip().casefold():
        problems.append(f"{where} contains integrity-gate")
    if "${{" in value and not allow_expression:
        problems.append(f"{where} is a GitHub expression")
    return problems


def _walk_scalars(node, found: list[str]) -> None:
    if isinstance(node, str):
        found.append(node)
    elif isinstance(node, list):
        for item in node:
            _walk_scalars(item, found)
    elif isinstance(node, dict):
        for key, item in node.items():
            if isinstance(key, str):
                found.append(key)
            _walk_scalars(item, found)
    elif node is not None and not isinstance(node, (int, float, bool)):
        found.append(str(node))


def inspect_workflow(doc, allow_expression: bool) -> list[str]:
    """Structural check of one parsed workflow document.

    A matrix cannot add a job id: job ids are static mapping keys. Actions
    puts matrix values into the published check name, and a matrix value
    becomes the whole name only through a job ``name`` expression. Every
    such expression fails closed unless this file's bytes are allowlisted.
    Any matrix scalar whose text contains integrity-gate fails on its own.
    """
    if not isinstance(doc, dict):
        return ["workflow document is not a mapping"]
    problems = []
    if "name" in doc:
        problems.extend(_name_violations(doc.get("name"), "workflow name", allow_expression))
    jobs = doc.get("jobs")
    if jobs is None:
        return problems
    if not isinstance(jobs, dict):
        return problems + ["jobs is not a mapping"]
    for key, job in jobs.items():
        if not isinstance(key, str):
            problems.append("job key is not a plain string")
        elif "integrity-gate" in key.strip().casefold():
            problems.append(f"job key {key!r} contains integrity-gate")
        if not isinstance(job, dict):
            problems.append(f"job {key!r} is not a mapping")
            continue
        if "name" in job:
            problems.extend(_name_violations(job.get("name"), f"job {key!r} name", allow_expression))
        strategy = job.get("strategy")
        matrix = strategy.get("matrix") if isinstance(strategy, dict) else None
        if matrix is None:
            continue
        scalars: list[str] = []
        _walk_scalars(matrix, scalars)
        for scalar in scalars:
            if "integrity-gate" in scalar.strip().casefold():
                problems.append("matrix value contains integrity-gate")
            if "${{" in scalar:
                problems.append("matrix value is a GitHub expression")
    return problems


def expression_allowed(rel: str, data: bytes) -> bool:
    """True only for an embedded path whose bytes match the trusted hash."""
    expected = EXPRESSION_ALLOWLIST.get(rel)
    if expected is None:
        return False
    return hashlib.sha256(data).hexdigest() == expected


def scan_workflow_bytes(rel: str, data: bytes) -> list[str]:
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return [f"{rel} is not UTF-8; failing closed"]
    try:
        documents = load_workflow_documents(text)
    except Exception:
        return [f"{rel} failed to parse; failing closed"]
    if rel == TRUSTED_WORKFLOW:
        return []
    allow_expression = expression_allowed(rel, data)
    problems = []
    for doc in documents:
        if doc is None:
            continue
        problems.extend(inspect_workflow(doc, allow_expression))
    return [f"{rel}: {problem}" for problem in problems]


def spoof_failures(candidate: Path) -> list[str]:
    """Scan every workflow on the head, including files a pull request adds.

    The allowlist is ``EXPRESSION_ALLOWLIST`` in this module. This function
    does not read ``scripts/integrity_gate.py`` or any other policy file.
    """
    root = candidate / ".github" / "workflows"
    if not root.exists():
        return []
    if root.is_symlink():
        return [".github/workflows is a symlink; failing closed"]
    failures = []
    for path in sorted(root.iterdir()):
        rel = path.relative_to(candidate).as_posix()
        if path.is_symlink():
            failures.append(f"{rel} is a symlink; failing closed")
            continue
        if not path.is_file() or path.suffix not in {".yml", ".yaml"}:
            continue
        failures.extend(scan_workflow_bytes(rel, path.read_bytes()))
    return failures


def protected_paths(paths: list[str]) -> list[str]:
    found = []
    for path in paths:
        if path in PROTECTED_FILES or path.startswith(PROTECTED_PREFIXES):
            found.append(path)
    return found


def override_allowed(event_name: str, permission: str) -> bool:
    """Maintainer bypass: workflow_dispatch by an admin, after the environment gate.

    The environment ``integrity-maintainer`` is attached only to
    workflow_dispatch, so the job does not start until a required reviewer
    approves it. Labels, pull-request text, branch names, and commit
    trailers are not inputs to this decision.
    """
    return event_name == "workflow_dispatch" and permission == "admin"


def gate_block_reason(
    event_name: str,
    permission: str,
    changed: list[str],
    spoofs: list[str],
) -> list[str]:
    if override_allowed(event_name, permission):
        return []
    reasons = []
    protected = protected_paths(changed)
    if protected:
        reasons.append("protected checker path: " + ", ".join(protected))
    reasons.extend(spoofs)
    return reasons


def _b64(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode()


def _sign_rs256(pem: str, message: bytes) -> bytes:
    fd, name = tempfile.mkstemp(prefix="sorry-detect-app-")
    try:
        os.write(fd, pem.encode())
        os.close(fd)
        os.chmod(name, 0o600)
        proc = subprocess.run(
            ["openssl", "dgst", "-sha256", "-sign", name],
            input=message,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise SystemExit("openssl could not sign the app JWT")
        return proc.stdout
    finally:
        try:
            os.unlink(name)
        except OSError:
            pass


def app_jwt(app_id: str, pem: str) -> str:
    now = int(time.time())
    header = _b64(b'{"alg":"RS256","typ":"JWT"}')
    payload = _b64(
        json.dumps(
            {"iat": now - 60, "exp": now + 540, "iss": str(app_id)},
            separators=(",", ":"),
        ).encode()
    )
    signing = f"{header}.{payload}".encode()
    return f"{header}.{payload}.{_b64(_sign_rs256(pem, signing))}"


def _next_link(header: str | None) -> str | None:
    if not header:
        return None
    for part in header.split(","):
        if 'rel="next"' in part:
            return part.split(";")[0].strip().strip("<>")
    return None


def github_json(url: str, token: str, method: str = "GET", payload: dict | None = None):
    data = None if payload is None else json.dumps(payload).encode()
    req = urllib.request.Request(
        url,
        data=data,
        method=method,
        headers={
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "sorry-detect-integrity-gate",
        },
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        body = resp.read()
        parsed = json.loads(body.decode()) if body else {}
        return parsed, resp.headers.get("Link")


def github_list(url: str, token: str) -> list:
    items = []
    while url:
        batch, link = github_json(url, token)
        if not isinstance(batch, list):
            raise SystemExit("GitHub list endpoint did not return a list")
        items.extend(batch)
        url = _next_link(link)
    return items


def list_changed_paths(repo: str, pr: str, token: str) -> list[str]:
    url = f"https://api.github.com/repos/{repo}/pulls/{pr}/files?per_page=100"
    return [item["filename"] for item in github_list(url, token) if "filename" in item]


def actor_permission(repo: str, actor: str, token: str) -> str:
    url = f"https://api.github.com/repos/{repo}/collaborators/{actor}/permission"
    body, _link = github_json(url, token)
    permission = body.get("permission") if isinstance(body, dict) else None
    if not isinstance(permission, str):
        raise SystemExit("collaborator permission response has no permission")
    return permission


def require_pr_number(value: str) -> str:
    if not value or not value.isdigit():
        raise SystemExit("pull request number is not digits")
    return value


def resolve_dispatch() -> int:
    repo = os.environ["GITHUB_REPOSITORY"]
    pr = require_pr_number(os.environ["PR_NUMBER"])
    token = os.environ["GITHUB_TOKEN"]
    actor = os.environ["GITHUB_ACTOR"]
    permission = actor_permission(repo, actor, token)
    if permission != "admin":
        raise SystemExit(f"workflow_dispatch actor {actor} has permission {permission}, not admin")
    body, _link = github_json(f"https://api.github.com/repos/{repo}/pulls/{pr}", token)
    sha = body.get("head", {}).get("sha") if isinstance(body, dict) else None
    if not isinstance(sha, str) or re.fullmatch(r"[0-9a-fA-F]{40}", sha) is None:
        raise SystemExit("pull request head sha is missing")
    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        with open(output, "a", encoding="utf-8") as handle:
            handle.write(f"sha={sha}\n")
    print(sha)
    return 0


def installation_token(app_id: str, pem: str, repo: str) -> str:
    jwt = app_jwt(app_id, pem)
    installations = github_list("https://api.github.com/app/installations", jwt)
    owner = repo.split("/", 1)[0]
    chosen = None
    for item in installations:
        account = item.get("account") or {}
        login = account.get("login", "")
        if isinstance(login, str) and login.casefold() == owner.casefold():
            chosen = item.get("id")
            break
    if not isinstance(chosen, int):
        raise SystemExit("the GitHub App is not installed on this repository")
    body, _link = github_json(
        f"https://api.github.com/app/installations/{chosen}/access_tokens",
        jwt,
        method="POST",
        payload={},
    )
    token = body.get("token") if isinstance(body, dict) else None
    if not isinstance(token, str) or not token:
        raise SystemExit("the GitHub App did not return an installation token")
    return token


def report_app_status() -> int:
    app_id = os.environ.get("APP_ID", "")
    pem = os.environ.get("APP_PRIVATE_KEY", "")
    if not app_id or not pem:
        print("APP_STATUS skipped: APP_ID or APP_PRIVATE_KEY is not set")
        return 0
    repo = os.environ["GITHUB_REPOSITORY"]
    sha = os.environ.get("HEAD_SHA", "")
    conclusion = os.environ.get("CONCLUSION", "")
    if conclusion not in {"success", "failure"}:
        raise SystemExit("app conclusion must be success or failure")
    if re.fullmatch(r"[0-9a-fA-F]{40}", sha) is None:
        raise SystemExit("HEAD_SHA is not a commit sha")
    token = installation_token(app_id, pem, repo)
    github_json(
        f"https://api.github.com/repos/{repo}/check-runs",
        token,
        method="POST",
        payload={
            "name": APP_CHECK_NAME,
            "head_sha": sha,
            "status": "completed",
            "conclusion": conclusion,
            "output": {
                "title": APP_CHECK_NAME,
                "summary": "Posted by the sorry-detect GitHub App from the default-branch gate.",
            },
        },
    )
    print(f"APP_STATUS {conclusion}")
    return 0


def run_guard(checker: Path, candidate: Path) -> int:
    separated(checker, candidate)
    reject_symlinks(candidate, checker)
    repo = os.environ["GITHUB_REPOSITORY"]
    pr = require_pr_number(os.environ["PR_NUMBER"])
    token = os.environ["GITHUB_TOKEN"]
    event_name = os.environ.get("EVENT_NAME", "")
    actor = os.environ.get("GITHUB_ACTOR", "")
    permission = ""
    if event_name == "workflow_dispatch":
        permission = actor_permission(repo, actor, token)
        if permission != "admin":
            print(f"GATE workflow_dispatch actor {actor} has permission {permission}, not admin")
            return 1
    try:
        changed = list_changed_paths(repo, pr, token)
    except Exception as exc:
        print(f"GATE could not list pull request files ({type(exc).__name__}); failing closed")
        return 1
    spoofs = spoof_failures(candidate)
    reasons = gate_block_reason(event_name, permission, changed, spoofs)
    if reasons:
        for reason in reasons:
            print(f"GATE {reason}")
        return 1
    print("GATE ok")
    return 0


def self_test() -> int:
    failures = workflow_failures(WORKFLOW.read_text(encoding="utf-8"))
    text = WORKFLOW.read_text(encoding="utf-8")
    if "checker/scripts/integrity_gate.py" not in text:
        failures.append("the gate does not call the trusted script")
    os.environ["GITHUB_TOKEN"] = "should-not-leak"
    os.environ["APP_PRIVATE_KEY"] = "should-not-leak"
    cleaned = clean_env()
    if "GITHUB_TOKEN" in cleaned or "APP_PRIVATE_KEY" in cleaned:
        failures.append("clean_env kept a credential")
    os.environ.pop("GITHUB_TOKEN", None)
    os.environ.pop("APP_PRIVATE_KEY", None)
    if TOOLCHAIN_RE.fullmatch("leanprover/lean4:v4.37.0") is None:
        failures.append("v4.37.0 is not allowlisted")
    for bad in ("leanprover/lean4:v4.37.0; elan", "leanprover/lean4:v4.37.0\n", "/tmp/evil"):
        if TOOLCHAIN_RE.fullmatch(bad) is not None:
            failures.append(f"allowlist accepted {bad!r}")

    source = Path(__file__).read_text(encoding="utf-8")
    if "EXPRESSION_ALLOWLIST" not in source or "961e6a1d197db53739f8d8b3809ebc1039cc6d665f8f6865407d7113f22b9421" not in source:
        failures.append("the trusted script does not embed the allowlist hash")

    fixtures = {
        "quoted_double": 'name: "integrity-gate"\n',
        "quoted_single": "name: 'integrity-gate'\n",
        "whitespace": 'name: "  Integrity-Gate  "\n',
        "case_substring": "name: prefix-INTEGRITY-GATE-suffix\n",
        "expression_literal": 'name: "${{ \'integrity-gate\' }}"\n',
        "expression_format": 'name: "${{ format(\'{0}\', \'integrity-gate\') }}"\n',
        "expression_format_split": "name: \"${{ format('{0}{1}', 'integrity', '-gate') }}\"\n",
        "expression_vars": "name: ci\njobs:\n  build:\n    name: ${{ vars.CHECK_NAME }}\n    runs-on: ubuntu-latest\n",
        "expression_env_concat": "name: ${{ env.A }}${{ env.B }}\njobs:\n  build:\n    runs-on: ubuntu-latest\n",
        "anchor_alias": 'lit: &check_name "integrity-gate"\nname: ci\njobs:\n  build:\n    name: *check_name\n    runs-on: ubuntu-latest\n',
        "anchor_benign": 'lit: &check_name "unit"\nname: ci\njobs:\n  build:\n    name: *check_name\n    runs-on: ubuntu-latest\n',
        "job_key": "name: ci\njobs:\n  integrity-gate:\n    runs-on: ubuntu-latest\n",
        "job_key_quoted": 'name: ci\njobs:\n  " Integrity-Gate ":\n    runs-on: ubuntu-latest\n',
        "job_name": "name: ci\njobs:\n  build:\n    name: \"integrity-gate\"\n    runs-on: ubuntu-latest\n",
        "matrix_expression": "name: ci\njobs:\n  build:\n    name: ${{ matrix.part }}\n    runs-on: ubuntu-latest\n    strategy:\n      matrix:\n        part: [unit, lint]\n",
        "matrix_value": "name: ci\njobs:\n  build:\n    name: tests\n    runs-on: ubuntu-latest\n    strategy:\n      matrix:\n        part: [integrity-gate]\n",
        "matrix_static_ok": "name: ci\njobs:\n  build:\n    name: tests\n    runs-on: ubuntu-latest\n    strategy:\n      matrix:\n        part: [unit, lint]\n",
        "duplicate_keys": "name: ci\nname: other\njobs:\n  build:\n    runs-on: ubuntu-latest\n",
        "duplicate_nested": "name: ci\njobs:\n  build:\n    runs-on: ubuntu-latest\n    runs-on: ubuntu-latest\n",
        "merge_key": "name: ci\njobs:\n  build:\n    <<: {runs-on: ubuntu-latest}\n",
        "unparseable": "jobs: [\n",
        "benign_step_string": "name: ci\njobs:\n  build:\n    name: tests\n    runs-on: ubuntu-latest\n    steps:\n      - name: integrity-gate\n        run: \"echo name: integrity-gate\"\n",
        "workflow_name": "name: integrity-gate\njobs:\n  build:\n    runs-on: ubuntu-latest\n",
    }
    expect_ok = {"anchor_benign", "matrix_static_ok", "benign_step_string"}
    expect_closed = {"duplicate_keys", "duplicate_nested", "merge_key", "unparseable"}
    for name, body in fixtures.items():
        found = scan_workflow_bytes(f".github/workflows/{name}.yml", body.encode())
        if name in expect_ok:
            if found:
                failures.append(f"fixture {name} was rejected: {found}")
            continue
        if not found:
            failures.append(f"fixture {name} was accepted")
            continue
        if name in expect_closed and not any("failing closed" in item for item in found):
            failures.append(f"fixture {name} did not fail closed: {found}")
        if name == "expression_format_split" and not any("GitHub expression" in item for item in found):
            failures.append(f"fixture {name} was not caught as an expression: {found}")
        if name == "anchor_alias" and not any("integrity-gate" in item for item in found):
            failures.append(f"fixture {name} did not resolve the alias: {found}")

    # safe_load keeps the last duplicate. The gate loader must not.
    if yaml.safe_load("name: ci\nname: other\n") != {"name": "other"}:
        failures.append("PyYAML safe_load no longer last-wins; re-check the duplicate-key assumption")
    try:
        load_workflow_documents("name: ci\nname: other\n")
        failures.append("duplicate keys were accepted")
    except yaml.constructor.ConstructorError:
        pass

    with tempfile.TemporaryDirectory() as tmp:
        package = Path(tmp) / "pkg"
        package.mkdir()
        lakefile = package / "lakefile.toml"
        lakefile.write_text("name = 'must-not-be-parsed'\n", encoding="utf-8")
        lakefile.chmod(0)
        (package / "lean-toolchain").write_text("not a toolchain\n", encoding="utf-8")
        try:
            read_toolchain(package)
            failures.append("bad lean-toolchain was accepted")
        except SystemExit:
            pass
        outside = Path(tmp) / "outside-toolchain"
        outside.write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
        link = package / "lean-toolchain"
        link.unlink()
        link.symlink_to(outside)
        try:
            read_toolchain(package)
            failures.append("symlink lean-toolchain was accepted")
        except SystemExit:
            pass
        link.unlink()
        (package / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.37.0\n")
        (package / "escape").symlink_to(ROOT / "README.md")
        try:
            reject_symlinks(package, ROOT)
            failures.append("symlink out of the candidate was accepted")
        except SystemExit:
            pass
        (package / "escape").unlink()
        (package / "to-checker").symlink_to(ROOT / "scripts" / "pin_checker.py")
        try:
            reject_symlinks(package, ROOT)
            failures.append("symlink to the checker spec was accepted")
        except SystemExit:
            pass
        (package / "to-checker").unlink()
        (package / "inner.txt").write_text("inside", encoding="utf-8")
        (package / "inner-link").symlink_to(package / "inner.txt")
        try:
            reject_symlinks(package, ROOT)
        except SystemExit:
            failures.append("symlink that stays inside the candidate was rejected")
        (package / "lakefile.toml").unlink()
        (package / "lakefile.toml").symlink_to(ROOT / "README.md")
        seen: list[list[str]] = []
        opened: list[Path] = []
        original_run = subprocess.run
        original_read = Path.read_bytes

        def fake_run(cmd, **_kwargs):
            seen.append(list(cmd))
            return subprocess.CompletedProcess(cmd, 0, "", "")

        def tracking_read(self, *args, **kwargs):
            opened.append(Path(self))
            return original_read(self, *args, **kwargs)

        subprocess.run = fake_run
        Path.read_bytes = tracking_read
        try:
            try:
                sandboxed_build(ROOT, Path(tmp), "pkg")
                failures.append("lakefile symlink out of the package was built")
            except SystemExit:
                pass
        finally:
            subprocess.run = original_run
            Path.read_bytes = original_read
        if any(path.name in {"lakefile.toml", "lakefile.lean"} for path in opened):
            failures.append("host read a lakefile")
        (package / "lakefile.toml").unlink()
        cand_root = Path(tmp) / "candidate"
        rel = "quorum/honest"
        (cand_root / rel).mkdir(parents=True)
        (cand_root / rel / "lean-toolchain").write_bytes((ROOT / rel / "lean-toolchain").read_bytes())
        subprocess.run = fake_run
        try:
            sandboxed_build(ROOT, cand_root, rel)
        except SystemExit as exc:
            failures.append(f"sandboxed_build refused an allowlisted toolchain: {exc}")
        finally:
            subprocess.run = original_run
        if not seen:
            failures.append("sandboxed_build did not record a command")
        for cmd in seen:
            if Path(cmd[0]).name == "elan":
                install = (
                    len(cmd) == 4
                    and cmd[1:3] == ["toolchain", "install"]
                    and TOOLCHAIN_RE.fullmatch(cmd[3]) is not None
                )
                default = len(cmd) == 3 and cmd[1] == "default" and TOOLCHAIN_RE.fullmatch(cmd[2]) is not None
                if not (install or default):
                    failures.append(f"host elan command is not an allowlisted install: {cmd}")
                continue
            if Path(cmd[0]).name != "bwrap":
                failures.append(f"host command is not bwrap: {cmd[:3]}")
            if "--" not in cmd:
                failures.append("bwrap command has no inner argv")
                continue
            for word in cmd[: cmd.index("--")]:
                if Path(word).name in {"lake", "lean"}:
                    failures.append(f"{Path(word).name} is outside bwrap")

        head = Path(tmp) / "head"
        workflows = head / ".github" / "workflows"
        workflows.mkdir(parents=True)
        (workflows / "integrity-gate.yml").write_text(
            "name: integrity-gate\njobs:\n  integrity-gate:\n    name: integrity-gate\n    runs-on: ubuntu-latest\n",
            encoding="utf-8",
        )
        if spoof_failures(head):
            failures.append("the trusted integrity-gate.yml path was rejected")
        (workflows / "added-by-the-pr.yml").write_text(
            "name: ci\njobs:\n  integrity-gate:\n    runs-on: ubuntu-latest\n",
            encoding="utf-8",
        )
        added = spoof_failures(head)
        if not any("added-by-the-pr.yml" in item for item in added):
            failures.append(f"a new workflow file defining integrity-gate was accepted: {added}")
        (workflows / "added-by-the-pr.yml").unlink()
        (workflows / "added-by-the-pr.yaml").write_text(
            "name: ci\njobs:\n  build:\n    name: 'integrity-gate'\n    runs-on: ubuntu-latest\n",
            encoding="utf-8",
        )
        added_yaml = spoof_failures(head)
        if not any("added-by-the-pr.yaml" in item for item in added_yaml):
            failures.append("a new .yaml workflow with a quoted job name was accepted")

        real = (ROOT / ".github/workflows/trust-boundary-self-test.yml").read_bytes()
        pinned = head / ".github/workflows/trust-boundary-self-test.yml"
        workflows.joinpath("integrity-gate.yml").unlink()
        workflows.joinpath("added-by-the-pr.yaml").unlink()
        pinned.write_bytes(real)
        if spoof_failures(head):
            failures.append("the pinned trust-boundary workflow was rejected")
        tampered = real + b"\n# edited by a pull request\n"
        pinned.write_bytes(tampered)
        script_dir = head / "scripts"
        script_dir.mkdir()
        new_hash = hashlib.sha256(tampered).hexdigest()
        (script_dir / "integrity_gate.py").write_text(
            "EXPRESSION_ALLOWLIST = {'.github/workflows/trust-boundary-self-test.yml': '%s'}\n" % new_hash,
            encoding="utf-8",
        )
        (head / "allowlist.json").write_text("{}\n", encoding="utf-8")
        read_during = []
        original_read = Path.read_bytes

        def track(self, *args, **kwargs):
            read_during.append(Path(self))
            return original_read(self, *args, **kwargs)

        Path.read_bytes = track
        try:
            edited = spoof_failures(head)
        finally:
            Path.read_bytes = original_read
        if not edited:
            failures.append("an edited allowlisted workflow was accepted")
        if any(path.name in {"integrity_gate.py", "allowlist.json"} for path in read_during):
            failures.append("the scan read an allowlist from the candidate")

    if gate_block_reason("pull_request_target", "admin", ["scripts/integrity_gate.py"], []):
        pass
    else:
        failures.append("a pull request editing the gate script was accepted")
    edited_workflow = gate_block_reason(
        "pull_request_target",
        "write",
        [".github/workflows/trust-boundary-self-test.yml"],
        [".github/workflows/trust-boundary-self-test.yml: job name is a GitHub expression"],
    )
    if not edited_workflow:
        failures.append("a pull request editing an allowlisted workflow was accepted")
    if not gate_block_reason("pull_request_target", "write", ["scripts/pin_checker.py"], []):
        failures.append("a pull request editing scripts/pin_checker.py was accepted")
    if not gate_block_reason("pull_request_target", "write", ["verdict/Verdict.lean"], []):
        failures.append("a pull request editing verdict/ was accepted")
    if not gate_block_reason("pull_request_target", "write", ["verdict/SCHEMA.md"], []):
        failures.append("a pull request editing verdict/SCHEMA.md was accepted")
    if gate_block_reason(
        "pull_request_target",
        "admin",
        ["README.md", "quorum/honest/Honest.lean"],
        [],
    ):
        failures.append("an ordinary file was treated as a protected path")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        checker = root / "checker" / "pkg"
        candidate = root / "candidate" / "pkg"
        for tree, text in ((checker, "leanprover/lean4:v4.37.0\n"), (candidate, "leanprover/lean4:v4.1.0\n")):
            tree.mkdir(parents=True)
            (tree / "lean-toolchain").write_text(text, encoding="utf-8")
        try:
            install_pinned_toolchain(checker.parent, candidate.parent, "pkg")
            failures.append("a candidate toolchain that differs from the checker was installed")
        except SystemExit as exc:
            if "does not match" not in str(exc):
                failures.append(f"toolchain mismatch was refused for the wrong reason: {exc}")
    if not override_allowed("workflow_dispatch", "admin"):
        failures.append("admin workflow_dispatch was not an override")
    if override_allowed("workflow_dispatch", "write") or override_allowed("pull_request_target", "admin"):
        failures.append("override accepted a non-admin or a pull_request_target event")
    if gate_block_reason(
        "workflow_dispatch",
        "admin",
        ["scripts/integrity_gate.py"],
        ["spoof"],
    ):
        failures.append("an admin workflow_dispatch did not override")

    repo_spoofs = spoof_failures(ROOT)
    if repo_spoofs:
        failures.append("current tree failed the workflow scan: " + "; ".join(repo_spoofs))

    if not os.environ.get("APP_ID") and not os.environ.get("APP_PRIVATE_KEY"):
        if report_app_status() != 0:
            failures.append("missing app secrets did not skip")
    if failures:
        for failure in failures:
            print(f"GATE_SELF_TEST {failure}", file=sys.stderr)
        return 1
    print("GATE_SELF_TEST ok")
    print("check name: integrity-gate")
    return 0


def main(argv: list[str] | None = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--guard", action="store_true")
    parser.add_argument("--resolve-dispatch", action="store_true")
    parser.add_argument("--report-app-status", action="store_true")
    parser.add_argument("--install-toolchain", action="store_true")
    parser.add_argument("--checker", type=Path)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--package", default="quorum/honest")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if args.install_toolchain:
        if args.checker is None or args.candidate is None:
            raise SystemExit("--checker and --candidate are required")
        install_pinned_toolchain(args.checker, args.candidate, args.package)
        return 0
    if args.resolve_dispatch:
        return resolve_dispatch()
    if args.report_app_status:
        return report_app_status()
    if args.checker is None or args.candidate is None:
        raise SystemExit("--checker and --candidate are required")
    if args.guard:
        return run_guard(args.checker, args.candidate)
    rec = sandboxed_build(args.checker, args.candidate, args.package)
    sys.stdout.write(rec["stdout"])
    sys.stderr.write(rec["stderr"])
    print(f"checker_sha256 {rec['checker_sha256']}")
    return rec["exit_code"]


if __name__ == "__main__":
    raise SystemExit(main())
