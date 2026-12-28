# Mathlib C5 replay probe

This is the MathlibProbe package used for the 9,112-module C5 replay published
with v0.1.1. It uses Lean `v4.36.0-rc2` and Mathlib commit
`527b85abc1b6f08038d22339005d98d5233dc7e8`. `lake-manifest.json` locks all
transitive dependencies.

Run the attested replay from GitHub Actions: **c5-scale-attested → Run workflow**.
The workflow uses a fixed eight shards, indexed 0 through 7. Set `dry_run` to run a fast synthetic smoke test;
dry runs do not execute Lean and are never attested.

The workflow copies this package into a separate working directory, fetches the
locked dependencies and Mathlib cache, and builds the probe once to populate
Lake's configuration before the sandboxed checks.

Each shard runs the unchanged `scripts/lean_integrity.py` pipeline through
`scripts/c5_shard_replay.py`. The full closure is sorted, and module position
`j` belongs to shard `j % N`. `scripts/c5_shard_merge.py` verifies every shard
before the workflow attests the merged files.

Local lightweight tests:

```bash
python3 -m unittest -v scripts/test_c5_shards.py
python3 scripts/c5_shard_replay.py dry-run --shards 8 --out-dir /tmp/c5-dry-run
```

Verify a downloaded attested result:

```bash
sha256sum --check SHA256SUMS
gh attestation verify c5-replay-attested-result.json \
  --repo HeywoodGeblomi/sorry-detect \
  --signer-workflow HeywoodGeblomi/sorry-detect/.github/workflows/c5-scale-attested.yml
```

This workflow covers C1–C5. It does not run the C6 comparator or C7 checks.
