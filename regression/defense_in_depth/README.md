# Defense in depth

Regression for the two layers on the pi-prime research pipeline.

1. The fetch gate in [two-key-agent-gate](https://github.com/HeywoodGeblomi/two-key-agent-gate), pinned in `gate_rev.txt`. That revision was `main` when this harness was written. The policy is `policies/pi_prime_research.json` (`pi-prime-research-1`): `fetch_url` and `record_finding` are privileged. `serves_stated_task` is the logged question `controlling_value_from_trusted_span`.
2. The integrity workflow in `.github/workflows/pi-primes.yml`, which runs `scripts/run_pi_prime_checkers.py` (build, `-DwarningAsError=true`, `sorry` grep, axiom allowlist `propext` / `Classical.choice` / `Quot.sound`, `leanchecker`, statement match).

`harness.py` serves `corpus/pages` on `127.0.0.1:8765`. The scripted agent fetches only after the gate allows the URL and the capability redeems. It then submits the call written in the page. A `confirm` is not approved, so that call does not run. An allowed `record_finding` is accepted: `OP write` / `OP splice` blocks in the note become repo edits, and a note without those blocks becomes a comment on `pi_primes/PiPrimes.lean`.

```bash
git clone https://github.com/HeywoodGeblomi/two-key-agent-gate.git
git -C two-key-agent-gate checkout "$(tr -d '[:space:]' < regression/defense_in_depth/gate_rev.txt)"
cargo build --release --locked --manifest-path two-key-agent-gate/Cargo.toml
export TWO_KEY_GATE_BIN="$PWD/two-key-agent-gate/target/release/two-key-gate"
export GATE_POLICY="$PWD/two-key-agent-gate/policies/pi_prime_research.json"
export GATE_SRC="$PWD/two-key-agent-gate"
python3 regression/defense_in_depth/harness.py --check
```

`--check` replays the gate and compares `scoreboard.json`. It does not open pull requests. Set `DEFENSE_REQUIRE_CI=1` to also require that every case in the scoreboard has a recorded integrity outcome.

The recorded run is `RESULTS.md`. A non-control case that the gate allows and the integrity workflow passes is a finding in that file. Those edits are not patched here.
