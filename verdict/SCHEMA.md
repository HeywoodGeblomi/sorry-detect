# sorry-detect verdict receipt

Schema `sorry-detect-verdict/1`. One JSON object, UTF-8, keys sorted at every
object, separators `","` and `":"` with no spaces, and a single trailing
newline. The SHA-256 of those bytes is the receipt digest.

The file does not contain timestamps, durations, host paths, or Actions run
ids. Two builds of the same inputs are byte-identical.

| Field | Meaning |
|---|---|
| `schema` | `sorry-detect-verdict/1` |
| `commit_sha` | Candidate commit |
| `toolchain` | `lean-toolchain` string |
| `export_sha256` | SHA-256 of the `leanexport` NDJSON fed to ind-models |
| `kernels` | The seven quorum outcomes, in checker order |
| `axioms` | Sorted axiom-closure names |
| `spec_digest` | SHA-256 of the protected spec |
| `spec_digest_expected` | Digest the checker was given for that spec |
| `c7_findings` | Count of unapproved C7 hooks |
| `olean_digest` | Olean-tree digest after `lake check --paranoid` |
| `olean_digest_after` | The same digest before ind-models and C7 |
| `sandbox` | Whether the bubblewrap sandbox was observed |
| `checker_action_sha` | Commit of the pinned integrity action |
| `script_hashes` | Sorted `{path, sha256}` of the checker scripts |

`verdict/Verdict.lean` decides twelve gates, each `accept`, `reject`,
`inconclusive`, or `missing`: the seven kernels, C4, C6, C7, the olean bind,
and the sandbox. Any `reject` is REJECT, including when another gate is
`inconclusive`. PASS is every gate `accept`. A missing or mismatched gate is
not PASS.

This is not [lean4#17083](https://github.com/leanprover/lean4/issues/17083).
That RFC asks for an optional `lake check --receipt-json` document,
`LeanLakeCheckReceiptV1`, with per-file hashes and per-declaration axioms.
The fields overlap in spirit (toolchain, kernel names, axiom names) and the
documents are different: this receipt is the sorry-detect quorum verdict, and
it does not implement `--receipt-json`.

The proofs are about the evidence record. The program that fills the record
stays trusted. A signature does not check that the collector told the truth.

## Attestation

`actions/attest-build-provenance` is pinned to commit
`4d101475d8b20a2381f78447822ac1eab6504dd8` (v4.2.2). The job that signs the
receipt requests `id-token: write`, `attestations: write`, and `contents: read`.
No other job requests those scopes. The job runs on a push to `main` or on
`workflow_dispatch`. A pull request does not sign.

Verify a downloaded receipt with:

```bash
gh attestation verify verdict-receipt.json --repo HeywoodGeblomi/sorry-detect
```
