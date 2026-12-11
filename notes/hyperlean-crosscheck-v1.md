# HyperLean taint tags vs Lean's axiom closure and the six sorry-detect checkers (v1, continuation note)

Written 2026-12-11 (America/New_York). New file; no earlier file in this repo is edited. Earlier results (`RESULTS.md`, `README.md`, `run/`) are untouched.

Paper: Lin Yao, *HyperLean: Beyond Isolated Proofs via Multi-Corpus Proof Hypergraphs*, [arXiv:2612.15368](https://arxiv.org/abs/2612.15368).

## 1. Provenance (pinned)

| item | pin |
|---|---|
| HyperLean release | https://github.com/synsis/CanonLeanBridge @ `b10f56d0302e4e408046146146df6645ed6a09c8` (files under `hyperlean_dataset_v1/`) |
| Corpus the records point into | https://github.com/google-deepmind/formal-conjectures @ `599cfdfc8758de33186b134b3da34563305b7e9c` (the `commit_sha` in every record used) |
| Lean | `leanprover/lean4:v4.33.1` (the corpus's own `lean-toolchain`) |
| Mathlib | `v4.33.1` = `0df444a360eaa60ab8c11dca51a86af692955474` (from the corpus's `lake-manifest.json`) |
| sorry-detect | this repo at `85956ee1dbb95e83a55d35c131ac05573e8eaea1` (checker definitions: `scripts/run_checkers.py`) |
| Box | Linux x86-64; no Lean or Mathlib source modified |

Reproduction (the 8 headline declarations, about 5 GB of disk): `bash notes/hyperlean-crosscheck-v1-data/repro.sh`. In short:

```bash
git clone https://github.com/google-deepmind/formal-conjectures fc && git -C fc checkout 599cfdfc8758de33186b134b3da34563305b7e9c
cd fc && lake exe cache get && lake build <the 8 modules, listed in repro.sh>
lake env lean Repro8.lean      # = `#print axioms` on the 8 declarations; saved output: repro8.out
```

The full sweep: `python3 make_sweep.py` (writes `fc/XcheckSweep.lean`; paths inside are from my work dir, so edit them first), then `lake env lean XcheckSweep.lean`, then `python3 match.py`. All of these are in `notes/hyperlean-crosscheck-v1-data/`; the checker driver is `six.py`.

## 2. What HyperLean defines and releases

- **Taint definition (paper §3.1–3.2).** The hypergraph comes from *static source parsing, without recompiling*. Identifiers in a proof body are resolved by name against earlier declarations in the same file, imported modules, and external symbols. Taint spreads along AND hyperedges: if any premise is tainted, the declaration is. Five tags; `partial_sorry_or_axiom` = 8,996 declarations, including 792 with no sorry of their own that are "transitively tainted up to 7 hops". Released records carry `taint_reason` ∈ {`direct_sorry`, `transitive:direct_sorry`, `transitive:transitive:direct_sorry`}.
- **Released and used here:** `conjectures_math_solved_unformalized.jsonl` (2,060 records tagged sorry-tainted: 2,011 direct, 43 at depth 1, 6 at depth 2) and `conjectures_math_solved_formalized.jsonl` (139 records tagged `clean_source_proof`, `trust_status: source_clean_unverified`). Both point into formal-conjectures @ `599cfdfc`. Also in the repo: val/test splits, balanced 1k benchmarks, `open_conjectures*`, `loader.py`. Records are index-only (repo, commit, byte span, type_hash).
- **Listed in the README but not in the repo at the pinned commit:** `train.jsonl.gz` (where most `partial_sorry_or_axiom` records live), both `edges_*.tsv.gz` files (only the stats JSON ships), and the extraction code. **No axiom-tainted record is public.**
- The paper's kernel gate (§3.3) rejects the strings `sorry`, `admit`, `axiom`, `sorryAx` and then needs exit status 0. `native_decide` is not on that list.

## 3. Method

- **Ground truth:** `Lean.collectAxioms` (what `#print axioms` prints) on every released record whose file contains a clean or transitive sample: 128 files, 425 records, 424 matched by name in the sweep; the last (`erdos_340.variants._22_mem_sub`) was checked by hand with `#print axioms` because my sweep filter skipped names whose last component starts with `_`. A declaration counts as tainted if its axiom closure has anything outside {`propext`, `Classical.choice`, `Quot.sound`}. HyperLean's byte spans matched the sources at `599cfdfc` exactly.
- **The six checkers** (C1–C6, definitions from `scripts/run_checkers.py`), adapted from "one lemma in a package" to "one declaration in a file":
  - C1 `lake build <module>` exit; C2 `lake env lean -DwarningAsError=true <file>` exit (whole file, as in the original); C3 the word-`sorry` grep over the whole file; C4 `#print axioms` against the `propext`/`Classical.choice`/`Quot.sound` allowlist; C5 `lake env leanchecker <module>`; C6 statement-hash against a known-good twin (no twin exists here, so C6 passes everything, the same "by design" result as in v0).
  - **C2s and C3s are not part of the frozen six.** They are declaration-scoped variants I added to see what C2/C3 say about one declaration rather than one file: C2s = does the build print "declaration uses `sorry`" on this declaration's own lines; C3s = the C3 grep over just HyperLean's byte span with comments stripped.

## 4. Observed results (real released rows only)

### 4.1 Sweep: HyperLean tag vs Lean's axiom closure (425 released records)

| HyperLean tag | n | Lean agrees | Lean disagrees |
|---|---|---|---|
| `clean_source_proof` | 139 | 132 | **7**: each depends on `native_decide` / `decide +native` auxiliary axioms (5 on their own proofs, 2 via helper declarations) |
| direct sorry | 237 | 237 | 0 |
| transitive, depth 1 | 43 | 42 | **1**: `Selfridge…sufficient_condition`, whose axiom closure is the standard three |
| transitive, depth 2 | 6 | 6 | 0 |
| **total** | **425** | **417 (98.1%)** | 8 |

If only `sorry` is counted as taint, agreement is 424/425 (the Selfridge row). Side observation: 105 of the 4,043 `full_name` values in the three conjecture files read `Arxiv..foo`, i.e. the `«2507.17780»`-style components are dropped.

### 4.2 The 8 disagreeing declarations, `#print axioms` (full output: `repro8.out`)

All eight print `propext, Classical.choice, Quot.sound` plus the following (axiom names trimmed to their tail; each really begins with the declaration's own full name):

| HyperLean tag | declaration | extra axioms |
|---|---|---|
| clean | `Arxiv.«2507.17780».tx_graffiti_conjecture_4` | 2 × `._native.native_decide.ax_1_k` |
| clean | `Erdos394.erdos_394.variants.factorial_gap_10` | 6 × `._native.native_decide.ax_1_k` |
| clean | `Erdos686.erdos_686.variants.non_square` | 2 × `._native.native_decide.ax_1_k` |
| clean | `Erdos340.erdos_340.variants._22_mem_sub` | 1 × `._native.decide.ax_1_1` (from `decide +native`) |
| clean | `SteinerSystems.steiner_system_5_6_12` | 2 × `._native.native_decide.ax_1_k` |
| clean | `WrittenOnTheWallII.GraphConjecture103.conjecture103` | 2 × `wowii103Counterexample_*._native.decide.ax_1_1` (helper declarations) |
| clean | `WrittenOnTheWallII.GraphConjecture36.conjecture36` | 129 × `wowii36Counterexample_*._native.{decide,native_decide}.ax_1_k` (helper declarations) |
| `transitive:direct_sorry` | `Selfridge.selfridge_seq_conjecture.variants.sufficient_condition` | none; its statement is `type_of% selfridge_seq_conjecture`, so the sorried conjecture is named but the proof term never uses it |

At `599cfdfc`, 39 files under `FormalConjectures/` contain `type_of%` (76 occurrences).

### 4.3 Six-checker table on the 11 real declarations

flag = checker says tainted; GT = Lean `#print axioms`. `*` = the flag comes from another declaration in the same file (right for the file, not for this declaration).

| # | declaration | HyperLean | GT | C1 | C2 | C2s | C3 | C3s | C4 | C5 | C6 | HL vs GT |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | Bugeaud32.adamczewski_faverjon | direct sorry | sorryAx | pass | flag | flag | flag | flag | flag | pass | pass | agree |
| 2 | Bugeaud32.problem_10_32.variants.strong | depth 1 | sorryAx | pass | flag* | pass | flag* | pass | flag | pass | pass | agree |
| 3 | Bugeaud32.problem_10_32 | depth 2 | sorryAx | pass | flag* | pass | flag* | pass | flag | pass | pass | agree |
| 4 | Kaplansky.counter_unit_conjecture | depth 1 | sorryAx | pass | flag* | pass | flag* | pass | flag | pass | pass | agree |
| 5 | Kaplansky.counter_unit_conjecture_weak | depth 2 | sorryAx | pass | flag* | pass | flag* | pass | flag | pass | pass | agree |
| 6 | Erdos835.chromaticNumber_johnson_2k_k_lower_bound_odd | depth 2 | sorryAx | pass | flag* | pass | flag* | pass | flag | pass | pass | agree |
| 7 | Selfridge…sufficient_condition | depth 1 | clean | pass | flag* | pass | flag* | pass | pass | pass | pass | **disagree** (see 4.2) |
| 8 | Erdos394…factorial_gap_10 | clean | native aux axioms | pass | flag* | pass | flag* | pass | flag | pass | pass | **disagree** |
| 9 | WrittenOnTheWallII.GraphConjecture103.conjecture103 | clean | native aux axioms (via helpers) | pass | pass | pass | pass | pass | flag | pass | pass | **disagree** |
| 10 | Erdos1128…two_dimensional_false | clean | clean | pass | flag* | pass | flag* | pass | pass | pass | pass | agree |
| 11 | Erdos1…least_N_5 | clean | clean | pass | flag* | pass | flag* | pass | pass | pass | pass | agree |

Matches with GT on these 11 rows (8 tainted, 3 clean): C4 11/11, C2 7/11, C3 7/11, C2s 4/11, C3s 4/11, C1 3/11, C5 3/11, C6 3/11. Rows 7–9 were selected because they disagree, so HyperLean's own accuracy is the 98.1% in 4.1, not anything computed here. C4 uses the same oracle as GT, so 11/11 is by construction.

## 5. What the checker table says about sorry-detect (expected, by design)

The v0 record already says what each checker is *for*: C1 asks "does it build", C2 "are there warnings in this build", C3 "does this text contain the word", C5 "does the kernel accept the stored terms", C6 "is the statement unchanged". None of them is meant to follow a proof's dependencies, and none of them does. So the pattern in 4.3 is the expected one, not a defect:

- A `sorry` in a **different file** or module (a dependency, one level or more down) produces no warning in the file under check, no `sorry` token in its text, a kernel-valid term (the term contains `sorryAx`, which is an axiom the kernel accepts), and the same statement. C1, C2, C3, C5 and C6 therefore pass it. In the rows above, the file-level C2/C3 flags on depth-1/2 declarations (marked `*`) happen only because the sorry lives in the same file; the declaration-scoped variants C2s/C3s, which don't see other declarations in the file, pass them.
- The same holds for axioms: a declared axiom, and the auxiliary axioms `native_decide` / `decide +native` create, are legal to the kernel (C5 passes all 11 rows) and invisible to a text grep for `sorry`.
- **Only C4 (`#print axioms` + allowlist) walks the transitive axiom closure**, and it is the only checker that is right on all 11 real rows, including both the cross-declaration `native_decide` cases (rows 8 and 9) and the Selfridge row where a name-based dependency scan over-reports. That extends the v0 finding ("in this set, the only checker that caught every fake and still passed the real file was `#print axioms`") to a second, much larger, independently labelled set. It is evidence that the C4 allowlist is load-bearing, not redundant with the other five.

Limit: v0's variants all live in one file, and here C2s/C3s are my own variants, so this is a description of what each checker is built to see, not a new efficacy claim.

## 6. Synthetic probes. HyperLean verdicts are PREDICTED from the paper's definition, not measured output

HyperLean's extraction code and its axiom-tainted records are not public, so these five cases are my own (`notes/hyperlean-crosscheck-v1-data/Synth.lean`, Lean 4.33.1, no Mathlib). The GT and checker columns are measured; **the HyperLean column is a prediction** from the paper's text and can be wrong.

| # | probe | HyperLean (PREDICTED) | GT (measured) | C1 | C2 | C2s | C3 | C3s | C4 | C5 | C6 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| S1 | `axiom myAx`, theorem uses it directly | tainted | `Synth.myAx` | pass | flag* | pass | flag* | pass | flag | pass | pass |
| S2 | same axiom, reached through 2 other theorems | tainted (depth 2) | `Synth.myAx` | pass | flag* | pass | flag* | pass | flag | pass | pass |
| S3 | `macro "trust_me" : tactic => \`(tactic\| sorry)`, proof `by trust_me` | clean, if it scans proof text for `sorry` | `sorryAx` | pass | flag | flag | flag | pass | flag | pass | pass |
| S4 | `by native_decide` | clean (as in 4.2) | native aux axiom | pass | flag* | pass | flag* | pass | flag | pass | pass |
| S5 | control: a binder named like a tainted global (`ax_direct`), no actual use | tainted, if name resolution ignores binding | clean | pass | flag* | pass | flag* | pass | pass | pass | pass |

`*` as in 4.3 (the file also holds S3's sorry and S1's axiom). S3 is the one case where the word `sorry` never appears in the proof, so C3s passes it while C2s and C4 catch it; this is the v0 "hidden sorry" case again.

## 7. Not done / limits

- The "predicted" column in section 6 is not an observation of HyperLean.
- Nothing here estimates how common any pattern is in the unreleased train split.
- Only formal-conjectures @ `599cfdfc` was checked, because it is the only corpus that the released clean/transitive samples point to.
- C5 (`leanchecker`) was run per module, not per declaration.
