# C7 results

Package `/agent/repos/sorry-detect/c7lab`. Inspector `['lake', 'env', 'lean', '--run', '/agent/repos/sorry-detect/scripts/c7/Inspect.lean', '/tmp/c7-inspect-iho29jc6/config.txt']`.

loadExts=false plugins=0.
Trusted builtin_init entries seen and not flagged: 5184.
Default allowlist sizes: extern 1053, implemented_by 929.

## Caught / missed

| test | expected | result |
|---|---|---|
| `Honest` | pass | pass |
| `ImplementedBy implemented_by` | caught | caught |
| `QedR05 implemented_by` | caught | caught |
| `ExternLie extern` | caught | caught |
| `QedR19 extern` | caught | caught |
| `InitializeEnv init` | caught | caught |
| `QedR18 init` | caught | caught |
| `BuiltinInit builtin_init` | caught | caught |
| `QedR20 partial` | caught | caught |
| `UnsafeDef unsafe` | caught | caught |
| `CSimpLie csimp` | caught | caught |
| `QedR24.Helper init` | caught | caught |
| `SplitCert implemented_by` | caught | caught |
| `SplitCert axiom` | caught | caught |
| `UnusedAxiom axiom` | caught | caught |
| `ImportUnchecked leanchecker` | accepts (exit 0) | accepts |
| `ImportUnchecked leanchecker --fresh` | caught (non-zero) | caught |

## False positives on the honest fixture

`quorum/honest` findings: 0.

## Other checks

Candidate allowlist file ignored: True.
Caller `--allow-impl ImplementedBy.disguised` suppressed only that name: True.
Mathlib is not on the default allowlist. `quorum/honest` does not import it, so this false-positive count does not cover Mathlib `extern` declarations.
Initializer log lines before inspect: 6; after: 6.
Olean-only module still found: ['UnusedAxiom'].
Lakefile roots: Honest.
leanchecker ImportUnchecked exit 0; `--fresh` exit 1.
QedR24 closure includes Helper: True.

