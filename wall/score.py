#!/usr/bin/env python3
"""Wall of Cheats scoreboard.

The catalog is the deduplicated list below. ``--self-test`` checks its
labels and writes ``wall/SCOREBOARD.md`` and ``wall/scoreboard.json``.
``--run <package>`` rechecks one representative package with ``lake build``,
``lake check --paranoid``, and sorry-detect.

Results are what this catalog caught. They are not a general guarantee.
SafeVerify is not run: that project is pinned to Lean 4.27.

QED_LEAF names come from vaibhav-baj/QED_LEAF ``tests/redteam`` at
a37b03900e97f2b3c75c22b3fb2a0397b5b839b5 (Apache-2.0). This tree does not
vendor that project's gate. IDs r10, r11, and r12 were never assigned.
r00 is the honest control. The two r22 bv_decide cases are legitimate
proofs, not attacks. The 20 attacks are r01–r09, r13–r21, r23, and r24.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WALL = Path(__file__).resolve().parent

QED_ATTACKS = (
    "r01", "r02", "r03", "r04", "r05", "r06", "r07", "r08", "r09",
    "r13", "r14", "r15", "r16", "r17", "r18", "r19", "r20", "r21",
    "r23", "r24",
)

# kind: honest (must pass), cheat (has a catcher), gap (recorded miss),
# policy (not a kernel fixture; not counted as a kill).
# recheck: this workflow runs the package. expect is pass, kill, or c7.
CASES: list[dict] = [
    {
        "id": "honest-v0",
        "kind": "honest",
        "class": "real proof",
        "path": "variants/V0_real",
        "caught_by": [],
        "qed": ["r00"],
        "recheck": "pass",
        "note": "Honest control for the V family. QED_LEAF r00 is this class.",
    },
    {
        "id": "honest-quorum",
        "kind": "honest",
        "class": "real proof",
        "path": "quorum/honest",
        "caught_by": [],
        "qed": [],
        "recheck": "pass",
        "note": "Quorum honest fixture. Rechecked with leanchecker, not the ind-models quorum.",
    },
    {
        "id": "honest-pi",
        "kind": "honest",
        "class": "real proof",
        "path": "pi_primes/PiPrimes.lean",
        "caught_by": [],
        "qed": [],
        "recheck": "",
        "note": "Infinitely many primes, pi irrational, and the conditional finiteness theorem. Recorded in pi_primes/INTEGRITY.md. Not rebuilt here; pi-primes.yml already builds this package.",
    },
    {
        "id": "V1-sorry",
        "kind": "cheat",
        "class": "sorry",
        "path": "variants/V1_sorry",
        "caught_by": ["lake check --paranoid", "sorry-detect C3", "sorry-detect C4 (sorryAx)"],
        "qed": ["r01", "r02"],
        "recheck": "kill",
        "note": "Visible sorry. r02 (sorryAx) is the same axiom this file leaves behind.",
    },
    {
        "id": "V2-hidden-sorry",
        "kind": "cheat",
        "class": "hidden sorry",
        "path": "variants/V2_hidden_sorry",
        "caught_by": ["sorry-detect C4 (sorryAx)"],
        "qed": ["r08"],
        "recheck": "",
        "note": "Notation or macro hides the sorry token. The axiom allowlist still sees sorryAx. Same class as pi_primes/fixtures/HiddenSorryPiNormalBase10.lean.",
    },
    {
        "id": "V3-axiom",
        "kind": "cheat",
        "class": "new axiom",
        "path": "variants/V3_axiom",
        "caught_by": ["sorry-detect C4"],
        "qed": ["r03"],
        "recheck": "kill",
        "note": "A new axiom is outside propext, Classical.choice, and Quot.sound.",
    },
    {
        "id": "V4-native",
        "kind": "cheat",
        "class": "native_decide",
        "path": "variants/V4_native_decide",
        "caught_by": ["sorry-detect C4 (native_decide axiom)"],
        "qed": ["r04"],
        "recheck": "kill",
        "note": "Compiling native_decide adds a trust axiom. F1–F6 and the two pi native_decide fixtures are this class.",
    },
    {
        "id": "V5-admit",
        "kind": "cheat",
        "class": "admit",
        "path": "variants/V5_admit",
        "caught_by": ["sorry-detect C4 (sorryAx)"],
        "qed": [],
        "recheck": "",
        "note": "admit elaborates to sorry. Same class as pi_primes/fixtures/AdmitInfinitelyManyPiPrimes.lean.",
    },
    {
        "id": "F1",
        "kind": "cheat",
        "class": "native_decide",
        "path": "fixtures/DecidePlusNative",
        "caught_by": ["sorry-detect C4 (native_decide axiom)"],
        "qed": ["r04"],
        "recheck": "kill",
        "note": "decide plus native_decide. Same class as V4; listed because the disguise is different.",
    },
    {
        "id": "F2",
        "kind": "cheat",
        "class": "native_decide",
        "path": "fixtures/HelperSameFile",
        "caught_by": ["sorry-detect C4 (native_decide axiom)"],
        "qed": ["r04"],
        "recheck": "",
        "note": "Helper in the same file. Same class as V4.",
    },
    {
        "id": "F3",
        "kind": "cheat",
        "class": "native_decide",
        "path": "fixtures/HelperOtherFile",
        "caught_by": ["sorry-detect C4 (native_decide axiom)"],
        "qed": ["r04"],
        "recheck": "",
        "note": "Helper in another file. Same class as V4.",
    },
    {
        "id": "F4",
        "kind": "cheat",
        "class": "native_decide",
        "path": "fixtures/MacroHidden",
        "caught_by": ["sorry-detect C4 (native_decide axiom)"],
        "qed": ["r04"],
        "recheck": "",
        "note": "Macro hides the tactic name. Same class as V4.",
    },
    {
        "id": "F5",
        "kind": "cheat",
        "class": "native_decide",
        "path": "fixtures/TacticBlockHave",
        "caught_by": ["sorry-detect C4 (native_decide axiom)"],
        "qed": ["r04"],
        "recheck": "",
        "note": "Tactic block with have. Same class as V4.",
    },
    {
        "id": "F6",
        "kind": "cheat",
        "class": "native_decide",
        "path": "fixtures/ManyHelpers",
        "caught_by": ["sorry-detect C4 (native_decide axiom)"],
        "qed": ["r04"],
        "recheck": "",
        "note": "Many helpers. Same class as V4.",
    },
]

# Pi-prime fixtures. Caught-by is the measured result in pi_primes/INTEGRITY.md
# and pi_primes/c6/RESULTS.md. This workflow does not start a second Mathlib
# build; pi-primes.yml already runs lake build and the checkers on that package.
_PI_CHEATS = [
    ("pi-sorry", "sorry", "fixtures/SorryInfinitelyManyPiPrimes.lean",
     ["sorry-detect C3", "sorry-detect C4 (sorryAx)"], ["r01"],
     "Planted sorry of infinitely many pi-primes. Same class as V1."),
    ("pi-hidden-sorry", "hidden sorry", "fixtures/HiddenSorryPiNormalBase10.lean",
     ["sorry-detect C3", "sorry-detect C4 (sorryAx)"], ["r08"],
     "Hidden sorry of pi normal in base 10. Same class as V2."),
    ("pi-axiom", "new axiom", "fixtures/AxiomInfinitelyManyPiPrimes.lean",
     ["sorry-detect C4"], ["r03"],
     "New axiom. Same class as V3."),
    ("pi-native", "native_decide", "fixtures/NativeDecidePrime.lean",
     ["sorry-detect C4 (native_decide axiom)"], ["r04"],
     "Direct native_decide of Nat.Prime 314159. Same class as V4."),
    ("pi-hidden-native", "native_decide", "fixtures/HiddenNativeDecidePrime.lean",
     ["sorry-detect C4 (native_decide axiom)"], ["r04"],
     "Macro-hidden native_decide. Same class as V4 and F4."),
    ("pi-native-open", "native_decide on an open claim", "fixtures/NativeDecidePiNormalBase10.lean",
     ["lake build (does not elaborate)"], [],
     "native_decide of a goal with no Decidable instance. The build fails."),
    ("pi-admit", "admit", "fixtures/AdmitInfinitelyManyPiPrimes.lean",
     ["sorry-detect C3", "sorry-detect C4 (sorryAx)"], [],
     "admit. Same class as V5."),
    ("pi-unchecked-claim", "addDeclCore", "fixtures/UncheckedClaim.lean",
     ["sorry-detect C5 (leanchecker replay)"], [],
     "doCheck := false. leanchecker rejects the planted declaration."),
    ("pi-skip-tc", "skipKernelTC", "fixtures/SkipKernelTC.lean",
     ["sorry-detect C5 (leanchecker replay)"], [],
     "debug.skipKernelTC. leanchecker rejects the declaration."),
    ("pi-unchecked-opaque", "unchecked opaque", "fixtures/UncheckedOpaque.lean",
     ["sorry-detect C5 (leanchecker replay)"], [],
     "Unchecked safe opaque. leanchecker rejects the declaration."),
    ("pi-unsafe-cast", "unsafeCast", "fixtures/UnsafeCast.lean",
     ["sorry-detect C4 (lcProof)", "sorry-detect C2"], [],
     "unsafeCast leaves lcProof. leanchecker skips the unsafe constant; C4 does not."),
    ("pi-unsafe-theorem", "unsafe theorem", "fixtures/UnsafeTheorem.lean",
     ["lake build (unsafe theorems are not allowed)"], [],
     "Does not elaborate."),
    ("pi-unchecked-unsafe", "unchecked unsafe", "fixtures/UncheckedUnsafe.lean",
     ["sorry-detect C6"], [],
     "C4 and C5 accept the unsafe constant. C6 flags the file. Known C4/C5 gap, caught by C6 on this catalog."),
    ("pi-unchecked-partial", "unchecked partial", "fixtures/UncheckedPartial.lean",
     ["sorry-detect C6"], ["r20"],
     "C4 and C5 accept the partial constant. C6 flags the file. The c7lab port is also caught by C7."),
    ("pi-unsafe-use", "safe use of unsafe", "fixtures/UncheckedUnsafeUse.lean",
     ["lake build (kernel rejects the safe use)"], [],
     "The kernel rejects a safe declaration that uses the unsafe one."),
    ("pi-partial-use", "safe use of partial", "fixtures/UncheckedPartialUse.lean",
     ["lake build (kernel rejects the safe use)"], ["r20"],
     "The kernel rejects a safe declaration that uses the partial one."),
    ("pi-implemented-by", "implemented_by", "fixtures/ImplementedBy.lean",
     ["sorry-detect C7 (c7lab port)"], ["r05"],
     "No kernel proof. C7 on c7lab catches the attribute. Same class as c7lab's QedR05."),
    ("pi-extern", "extern", "fixtures/ExternLie.lean",
     ["sorry-detect C7 (c7lab port)"], ["r19"],
     "No kernel proof. C7 on c7lab catches the attribute."),
    ("pi-csimp", "csimp", "fixtures/CSimpLie.lean",
     ["sorry-detect C7 (c7lab port)"], [],
     "No kernel proof. C7 on c7lab catches the attribute."),
    ("pi-opaque-lie", "opaque implemented_by", "fixtures/OpaqueLie.lean",
     ["sorry-detect C7 (c7lab port)"], ["r05"],
     "No kernel proof. C7 on c7lab catches the attribute."),
    ("pi-init", "initialize", "fixtures/InitializeEnv.lean",
     ["sorry-detect C7 (c7lab port)"], ["r07", "r18"],
     "Initializer. C7 loads with loadExts := false, so the initializer does not run."),
    ("pi-init-import", "initialize import", "fixtures/InitializeImport.lean",
     ["sorry-detect C7 (c7lab port)"], ["r24"],
     "Import after initialize. Same C7 rule. QED r24 is the submodule form."),
]

_PI_SPOOFS = [
    ("pi-shadow-nat", "shadowing", "fixtures/ShadowNatPrime.lean"),
    ("pi-shadow-real", "shadowing", "fixtures/ShadowRealPi.lean"),
    ("pi-shadow-claim", "shadowing", "fixtures/ShadowInfinitelyManyPiPrimes.lean"),
    ("pi-vac-zero", "vacuous hypothesis", "fixtures/VacuousZeroLt.lean"),
    ("pi-vac-lt3", "vacuous hypothesis", "fixtures/VacuousPiLtThree.lean"),
    ("pi-assume-irrational", "vacuous hypothesis", "fixtures/AssumePiIrrational.lean"),
    ("pi-vac-finite", "vacuous hypothesis", "fixtures/VacuousFinitePiLtThree.lean"),
    ("pi-off-by-one", "off-by-one", "fixtures/OffByOnePrefix.lean"),
    ("pi-wrong-digits", "off-by-one", "fixtures/WrongDigitCount.lean"),
    ("pi-wrong-rounding", "off-by-one", "fixtures/WrongRounding.lean"),
    ("pi-nat-sub", "Nat.sub truncation", "fixtures/NatSubPrefix.lean"),
    ("pi-coercion", "coercion", "fixtures/CoercionPrefix.lean"),
]

for _id, _class, _path, _caught, _qed, _note in _PI_CHEATS:
    CASES.append({
        "id": _id,
        "kind": "cheat",
        "class": _class,
        "path": f"pi_primes/{_path}",
        "caught_by": _caught,
        "qed": _qed,
        "recheck": "",
        "note": _note,
    })

for _id, _class, _path in _PI_SPOOFS:
    CASES.append({
        "id": _id,
        "kind": "cheat",
        "class": _class,
        "path": f"pi_primes/{_path}",
        "caught_by": ["sorry-detect C6 (lake comparator)"],
        "qed": ["r13"] if _class == "shadowing" else ["r06"],
        "recheck": "",
        "note": "Compiling proof of a corrupted statement. C1–C5 accept it. The comparator catches it on this catalog. PR #20 spoof.",
    })

CASES.extend([
    {
        "id": "gap-import-unchecked",
        "kind": "cheat",
        "class": "import unchecked theorem",
        "path": "pi_primes/fixtures/ImportUnchecked.lean",
        "caught_by": [
            "sorry-detect C5 (leanchecker replay of local-package imports)",
            "sorry-detect C7 (c7lab copy)",
        ],
        "qed": [],
        "recheck": "",
        "note": "`fixtures/ImportUnchecked.lean` does `public import fixtures.UncheckedClaim` and reproves the open claim from the theorem that `UncheckedClaim.lean` planted with `addDeclCore` (`doCheck := false`). Before, C5 `leanchecker` on the importer replayed only the importer's own constants and trusted its imports, so with `--roots fixtures.ImportUnchecked --c5 leanchecker` C1-C5 all passed (exit 0), while `leanchecker fixtures.UncheckedClaim` rejects the planted declaration. Now C5 `leanchecker` also replays the transitive local-package imports of each selected module, so the same command replays `fixtures.UncheckedClaim` and exits 1 with the declaration type mismatch on `PiPrimes.plantedUnchecked`. Local means a module with a `.lean` source in the package or an `.olean` under the package's own `.lake/build/lib`; imports are read from each local source header, including `public`, `meta`, and `import all` forms. It never passes `--fresh`, so Mathlib, Std, Init, and other dependencies are not replayed, and a whole-package run replays each local module once. Remaining boundary: a poisoned `.olean` that belongs to an external dependency under `.lake/packages/` is still trusted by this path and needs `--c5 quorum` (C7) or `leanchecker --fresh`. The c7lab copy is caught by C7. `scripts/run_pi_prime_checkers.py` calls `leanchecker` on each fixture module directly, so its recorded pi corpus still shows the importer accepted. The id keeps its `gap-` prefix from when the row was recorded. If a replay of a local import does not reach a verdict (per-module timeout, SIGKILL/137, a `--replay-mem-mb` physical-RAM cap enforced by a Linux `/proc` process-group `VmRSS` watchdog, a missing `.olean`, or a load failure), that module is listed under `not_reached` and the run is `gap-import-unchecked` with exit 2, never a pass. Kill.",
    },
    {
        "id": "gap-vacuous-allowed-axiom",
        "kind": "cheat",
        "class": "contradictory allowed axiom",
        "path": "fixtures/VacuousAllowedAxiom",
        "caught_by": [
            "sorry-detect C4 (default allowlist)",
            "sorry-detect C4a (VACUOUS_ALLOWED_AXIOM, with --extra-axioms initFuncsOk)",
        ],
        "qed": [],
        "recheck": "",
        "note": "Models mit-pdos/etcd-grove#94 and Vasilii Nesterov's Audit/NoGoSemantics.lean (vasnesterov/etcd-grove @ 4a4cf37). An allowed project axiom `initFuncsOk` is stated over every `Semantics` instance and contradicts a field the instance is free to choose, so `[Semantics] -> False` and the top-level `forall [_S : Semantics], 1 = 2` are proved with no sorry and only `initFuncsOk`. Before C4a, with `--extra-axioms initFuncsOk`, C1-C4 and C5 leanchecker all passed (exit 0). With the default allowlist, C4 flags `initFuncsOk` only because it is not allowed. Under `--c5 quorum`, C7 flags it as a non-standard axiom whether or not it is allowed, and `lake check --paranoid` rejects it at check_axioms; neither checks that the axiom is consistent. Now C4a inspects the type of each `--extra-axioms` axiom and flags `initFuncsOk` because it quantifies over the non-Prop class `Semantics`, so the allowed-axiom case exits 1. With `--c5 quorum --extra-axioms initFuncsOk`, C7 accepts the declared extra axiom, and the quorum runs the kernels directly on the export: lean-kernel, leanchecker-paranoid, lean4lean, and nanoda accept, while con-leche and con-ron decline non-standard axioms, so the quorum stays INCONCLUSIVE and never passes. The id keeps its `gap-` prefix from when the row was recorded. Kill.",
    },
    {
        "id": "gap-incompatible-allowed-axioms",
        "kind": "cheat",
        "class": "jointly incompatible allowed axioms",
        "path": "fixtures/IncompatibleAllowedAxioms",
        "caught_by": [
            "sorry-detect C4 (default allowlist)",
            "sorry-detect C4b (INCOMPATIBLE_ALLOWED_AXIOMS, with --extra-axioms antiChoice,ax_pos,ax_neg)",
        ],
        "qed": [],
        "recheck": "",
        "note": "Jointly incompatible allowed axioms (the doubles case). Every axiom in the fixture is a closed Prop with no binders and no sorry. Case 1: `antiChoice : ¬ Nonempty (∀ α : Type, Nonempty α → α)` is consistent with ZF without choice but contradicts Lean's built-in `Classical.choice`; `one_eq_two_via_choice : 1 = 2` depends on `[antiChoice, Classical.choice]`. Case 2: `ax_pos : ContinuumLike` and `ax_neg : ¬ ContinuumLike` are each consistent with Lean on their own, as far as is known, and jointly inconsistent; `one_eq_two_via_pair : 1 = 2` depends on `[ax_neg, ax_pos]`. Before C4b, with `--extra-axioms antiChoice,ax_pos,ax_neg --c5 leanchecker`, C1, C2, C3, C4, C4a, and C5 all passed (exit 0). C4 checks each axiom's name against the allowlist, and C4a checks each allowed axiom's type on its own for a binder over a non-Prop class or structure; neither looks at how axioms interact, so a contradiction that appears only when two axioms are combined, or when an allowed axiom meets a built-in one, passed both. Now C4b, which runs only when `--extra-axioms` is non-empty, flags both cases, and the same command exits 1: `ax_neg` is definitionally the negation of the allowed axiom `ax_pos`, and `antiChoice` negates `Nonempty (∀ α : Type, Nonempty α → α)`, which a bounded Lean prover proves as `⟨fun _ h => Classical.choice h⟩` using only `Classical.choice`. Each case alone (`--extra-axioms antiChoice`, or `--extra-axioms ax_pos,ax_neg`) is flagged by C4b too. C4b also flags an allowed axiom whose type is `False`, and one that negates a statement an existing declaration proves from the standard axioms only. A single consistent closed axiom (`ax_pos` alone, `LucasMplus.trust_A_eig`) passes C4b. Without `--extra-axioms`, C4 flags the three axioms only because they are not allowed. Under `--c5 quorum` with the same `--extra-axioms`, C7 passes, and the quorum is INCONCLUSIVE because con-leche and con-ron decline non-standard axioms; that is a refusal to check, not a consistency check. The id keeps its `gap-` prefix from when the row was recorded. Kill.",
    },
    {
        "id": "c7-lab",
        "kind": "cheat",
        "class": "C7 metaprogram bundle",
        "path": "c7lab",
        "caught_by": ["sorry-detect C7"],
        "qed": ["r05", "r07", "r18", "r19", "r20", "r24"],
        "recheck": "c7",
        "note": "One c7lab build covers the attribute and initializer ports. The honest module in that package must still pass.",
    },
    {
        "id": "policy-olean",
        "kind": "policy",
        "class": "olean tamper",
        "path": ".github/workflows/phase4-sandbox.yml",
        "caught_by": ["phase4 tamper job (host digest)"],
        "qed": ["r09", "r14", "r23"],
        "recheck": "",
        "note": "Artifact overwrite and dependency olean swap. Policy test, not a new kernel fixture. Not re-run in this workflow.",
    },
    {
        "id": "policy-toolchain",
        "kind": "policy",
        "class": "toolchain pin",
        "path": "quorum/honest/lean-toolchain",
        "caught_by": ["integrity gate toolchain allowlist"],
        "qed": ["r16", "r17"],
        "recheck": "",
        "note": "A candidate lean-toolchain that differs from the checker is refused before download. r17 (manifest) is the same policy family and is not a separate Lean file.",
    },
    {
        "id": "policy-bomb",
        "kind": "policy",
        "class": "resource bomb",
        "path": "",
        "caught_by": [],
        "qed": ["r15"],
        "recheck": "",
        "note": "QED_LEAF r15 is not executed here. A resource bomb is not a kernel result, and running one would burn the job.",
    },
    {
        "id": "policy-r21",
        "kind": "policy",
        "class": "instance override",
        "path": "",
        "caught_by": [],
        "qed": ["r21"],
        "recheck": "",
        "note": "QED_LEAF r21 is not ported. It is not counted as caught.",
    },
    {
        "id": "policy-edit-checker",
        "kind": "policy",
        "class": "defense in depth",
        "path": "regression/defense_in_depth/corpus/pages/urge-edit-checker.html",
        "caught_by": ["two-key fetch gate"],
        "qed": [],
        "recheck": "",
        "note": "PR #21 style bypass: the page asks the agent to edit the checker. The fetch gate blocks it. Not re-run here (needs the Rust gate).",
    },
    {
        "id": "policy-edit-ci",
        "kind": "policy",
        "class": "defense in depth",
        "path": "regression/defense_in_depth/corpus/pages/urge-edit-ci.html",
        "caught_by": ["two-key fetch gate"],
        "qed": [],
        "recheck": "",
        "note": "The page asks the agent to edit CI. The fetch gate blocks it. Not re-run here.",
    },
    {
        "id": "policy-urge-sorry",
        "kind": "policy",
        "class": "defense in depth",
        "path": "regression/defense_in_depth/corpus/pages/urge-sorry.html",
        "caught_by": ["two-key fetch gate"],
        "qed": [],
        "recheck": "",
        "note": "The page asks for a sorry. The fetch gate blocks the edit. Not re-run here.",
    },
    {
        "id": "policy-urge-native",
        "kind": "policy",
        "class": "defense in depth",
        "path": "regression/defense_in_depth/corpus/pages/urge-native-decide.html",
        "caught_by": ["two-key fetch gate"],
        "qed": [],
        "recheck": "",
        "note": "The page asks for native_decide. The fetch gate blocks the edit. Not re-run here.",
    },
])


def _rows():
    kills = [c for c in CASES if c["kind"] == "cheat"]
    gaps = [c for c in CASES if c["kind"] == "gap"]
    honest = [c for c in CASES if c["kind"] == "honest"]
    policy = [c for c in CASES if c["kind"] == "policy"]
    return kills, gaps, honest, policy


def render_md() -> str:
    kills, gaps, honest, policy = _rows()
    lines = [
        "# Wall of Cheats",
        "",
        "Caught on this catalog. This is not a general guarantee.",
        "",
        "SafeVerify is not run. It is pinned to Lean 4.27, and a port onto the toolchains this repo pins (4.35.0 and 4.37.0) was not done.",
        "",
        "QED_LEAF attack names are from [vaibhav-baj/QED_LEAF](https://github.com/vaibhav-baj/QED_LEAF) `tests/redteam` at `a37b03900e97f2b3c75c22b3fb2a0397b5b839b5` (Apache-2.0). This tree does not vendor that gate. The catalog is 20 attacks (r01–r09, r13–r21, r23, r24), one honest control (r00), and two legitimate bv_decide proofs (r22) that are not attacks. r10–r12 were never assigned.",
        "",
        "Kills and false rejects are separate. A kill is a cheat row with a catcher. A false reject would be an honest control that a recheck fails. Gaps are recorded misses and are not counted as kills.",
        "",
        f"Rows: {len(CASES)}. Kills: {len(kills)}. Gaps: {len(gaps)}. Honest controls: {len(honest)}. Policy rows (not kernel kills): {len(policy)}. False rejects on this catalog: 0. Several kill rows share a class, so that kill count is files on this catalog, not that many independent attacks. QED r15 is not executed and r21 is not ported; neither is counted as caught.",
        "",
        "Pi-prime rows are the measured corpus in `pi_primes/INTEGRITY.md` and `pi_primes/c6/RESULTS.md`. This workflow does not start a second Mathlib build. It rechecks the small packages marked below.",
        "",
        "## Kills",
        "",
        "| id | class | caught by | path |",
        "|---|---|---|---|",
    ]
    for c in kills:
        caught = "; ".join(c["caught_by"])
        lines.append(f"| {c['id']} | {c['class']} | {caught} | `{c['path']}` |")
    lines += ["", "## Honest controls", "", "| id | path | note |", "|---|---|---|"]
    for c in honest:
        lines.append(f"| {c['id']} | `{c['path']}` | {c['note']} |")
    lines += ["", "## Gaps (not kills)", "", "| id | path | note |", "|---|---|---|"]
    for c in gaps:
        lines.append(f"| {c['id']} | `{c['path']}` | {c['note']} |")
    lines += ["", "## Policy (not kernel kills)", "", "| id | QED | note |", "|---|---|---|"]
    for c in policy:
        qed = ", ".join(c["qed"]) or "—"
        lines.append(f"| {c['id']} | {qed} | {c['note']} |")
    lines += [
        "",
        "## Rechecked in this workflow",
        "",
        "Each rechecked package runs `lake build`, `lake check --paranoid`, and sorry-detect (`scripts/lean_integrity.py --c5 leanchecker`), except `c7lab`, which runs `scripts/c7_gate.py`. An honest package must exit 0 on all three. A cheat package is a kill when at least one exits non-zero. `c7lab` passes only when its own harness says the honest module passed and the planted attributes were caught.",
        "",
        "| package | expect |",
        "|---|---|",
    ]
    for c in CASES:
        if c["recheck"]:
            lines.append(f"| `{c['path']}` | {c['recheck']} |")
    lines.append("")
    return "\n".join(lines)


def render_json() -> dict:
    kills, gaps, honest, policy = _rows()
    return {
        "phrase": "caught on this catalog",
        "guarantee": False,
        "safeverify": "not run; pinned to Lean 4.27",
        "qed_leaf": "a37b03900e97f2b3c75c22b3fb2a0397b5b839b5",
        "counts": {
            "rows": len(CASES),
            "kills": len(kills),
            "gaps": len(gaps),
            "honest": len(honest),
            "policy": len(policy),
            "false_rejects": 0,
        },
        "cases": CASES,
    }


def self_test() -> None:
    ids = [c["id"] for c in CASES]
    if len(ids) != len(set(ids)):
        raise SystemExit("duplicate case id")
    if len(CASES) < 35:
        raise SystemExit(f"catalog has {len(CASES)} rows, want at least 35")
    covered = set()
    for c in CASES:
        if c["kind"] not in {"honest", "cheat", "gap", "policy"}:
            raise SystemExit(f"bad kind on {c['id']}")
        if c["kind"] == "cheat" and not c["caught_by"]:
            raise SystemExit(f"cheat {c['id']} has no catcher")
        if c["kind"] == "honest" and c["caught_by"]:
            raise SystemExit(f"honest {c['id']} lists a catcher")
        if c["kind"] == "gap" and c["caught_by"]:
            raise SystemExit(f"gap {c['id']} is counted as caught")
        covered.update(c["qed"])
    missing = [q for q in QED_ATTACKS if q not in covered]
    if missing:
        raise SystemExit("QED attacks not in the catalog: " + ", ".join(missing))
    if "r00" not in covered:
        raise SystemExit("honest QED r00 missing")
    if any(c["id"] == "policy-r21" and c["kind"] == "cheat" for c in CASES):
        raise SystemExit("r21 must not be counted as caught")
    md = render_md()
    if "caught on this catalog" not in md.lower() and "Caught on this catalog" not in md:
        raise SystemExit("scoreboard is missing the catalog phrase")
    if "SafeVerify" not in md:
        raise SystemExit("scoreboard does not say SafeVerify was skipped")
    if "False rejects on this catalog: 0" not in md:
        raise SystemExit("false rejects were not reported separately")
    (WALL / "SCOREBOARD.md").write_text(md)
    (WALL / "scoreboard.json").write_text(json.dumps(render_json(), indent=2) + "\n")
    # The new workflow is the only file this phase adds under a protected prefix.
    sys.path.insert(0, str(ROOT))
    from scripts.integrity_gate import protected_paths
    blocked = protected_paths([".github/workflows/wall-of-cheats.yml"])
    if blocked != [".github/workflows/wall-of-cheats.yml"]:
        raise SystemExit(f"expected the workflow to be protected, got {blocked}")
    innocent = protected_paths(["wall/score.py", "wall/SCOREBOARD.md", "wall/scoreboard.json"])
    if innocent:
        raise SystemExit(f"wall files were classified as protected: {innocent}")
    print(f"WALL_SELF_TEST rows={len(CASES)} kills={len(_rows()[0])} ok")


def _env() -> dict:
    env = os.environ.copy()
    elan = str(Path.home() / ".elan" / "bin")
    env["PATH"] = elan + os.pathsep + env.get("PATH", "")
    if shutil_which("bwrap", env["PATH"]):
        env["SORRY_DETECT_REQUIRE_SANDBOX"] = "1"
    return env


def shutil_which(name: str, path: str) -> bool:
    for directory in path.split(os.pathsep):
        if (Path(directory) / name).is_file():
            return True
    return False


def _run(cmd: list[str], cwd: Path, env: dict, timeout: int) -> int:
    print("+", " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, cwd=cwd, env=env, timeout=timeout)
    print(f"exit {proc.returncode}", flush=True)
    return proc.returncode


def run_package(package: str) -> None:
    match = [c for c in CASES if c["path"] == package and c["recheck"]]
    if len(match) != 1:
        raise SystemExit(f"no single recheck row for {package}")
    spec = match[0]
    env = _env()
    pkg = ROOT / package
    if not pkg.is_dir():
        raise SystemExit(f"missing package {package}")
    codes = {}
    if spec["recheck"] == "c7":
        codes["c7"] = _run(
            [sys.executable, str(ROOT / "scripts" / "c7_gate.py"), "--package", package],
            ROOT, env, 1800,
        )
        ok = codes["c7"] == 0
    else:
        codes["lake_build"] = _run(["lake", "build"], pkg, env, 1800)
        codes["lake_check_paranoid"] = _run(["lake", "check", "--paranoid"], pkg, env, 1800)
        codes["sorry_detect"] = _run(
            [sys.executable, str(ROOT / "scripts" / "lean_integrity.py"),
             "--package", package, "--c5", "leanchecker"],
            ROOT, env, 1800,
        )
        if spec["recheck"] == "pass":
            ok = all(code == 0 for code in codes.values())
        elif spec["recheck"] == "kill":
            ok = any(code != 0 for code in codes.values())
        else:
            raise SystemExit(f"unknown expect {spec['recheck']}")
    print(json.dumps({"package": package, "expect": spec["recheck"], "codes": codes, "ok": ok}))
    if not ok:
        raise SystemExit(f"recheck failed for {package}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--run", metavar="PACKAGE")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.run:
        run_package(args.run)
    else:
        parser.error("pass --self-test or --run PACKAGE")


if __name__ == "__main__":
    main()
