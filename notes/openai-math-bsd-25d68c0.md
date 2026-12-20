# Read-only static and statement audit: `openai/math` BSD (`25d68c0`)

Date: 2026-12-20.  
Target: [`openai/math`](https://github.com/openai/math) at commit `25d68c071b4859f800ddbe07a3d51f37830104d2` (`"Merge pull request #10 from openai/codex/update-12-19"`, 2026-12-20 01:19:35 UTC).

## Scope and non-claims

This note records a **read-only static and source-level statement audit** of the Weak BSD solution cone in `openai/math` at `25d68c0`.

- **Verified here:** git blob integrity against the `25d68c0` tree, source-level statement comparison against `ComparatorChallenges/BSD.lean` and `google-deepmind/formal-conjectures`, transitive local import cone mapping, comment- and string-aware static trust-escape scanning, and CI/build-target inspection.
- **Not run here:** `lake build`, `leanchecker` kernel replay, `#print axioms`, or `comparator` elaborated-type checking. This note makes **no claim** that the Lean proof compiles, passes kernel replay, or is free of elaboration-time issues.

## 1. Snapshot and toolchain

- `lean/` tree verified blob-for-blob by SHA-1 against GitHub's git tree for `25d68c0`: 236,656 checked files, 0 differences (`lean/` complete: 235,903 `.lean` files, 41,549,300 lines).
- Toolchain (`lean/lean-toolchain`): `leanprover/lean4:v4.34.1`.
- Mathlib pin (`lean/lake-manifest.json`): `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Artifacts: 0 `.olean` files in the snapshot and 0 GitHub releases.
- CI: the only workflow in `.github/workflows/` is `lock-prs.yml` (locks pull request conversations). There is no build, axiom, or comparator CI.

## 2. Statement fidelity (`WeakBSD`): PASS at source level

`lean/ComparatorChallenges/BSD.json`:
- `challenge_module`: `ComparatorChallenges.BSD`
- `solution_module`: `OAI.NumberTheory.BSD.WeakBSD`
- `theorem_names`: `["WeierstrassCurve.Affine.Rat.weakBSD"]`
- `definition_names`: `[]`
- `permitted_axioms`: `["propext", "Classical.choice", "Quot.sound"]`
- `enable_nanoda`: `false`

Diffing `ComparatorChallenges/BSD.lean` against `OAI/NumberTheory/BSD/WeakBSD.lean` shows only:
1. Four extra imports in the solution (lines 21–24): `OAI.NumberTheory.BSD.RADCOM`, `OAI.NumberTheory.RankCircuits.LT.Coda`, `OAI.NumberTheory.RankCircuits.XL.Classic.Song`, `OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof`.
2. Two private bridge lemmas (lines 26–60): `atlas_coeff` and `lSeries_eq`.
3. The proof body (challenge line 57 is `sorry`; solution lines 97–104 give the proof).

The statement block is otherwise textually identical and matches current `google-deepmind/formal-conjectures` `main` (`FormalConjectures/Millennium/BSD.lean` and `FormalConjectures/Wikipedia/HasseWeil.lean`, upstream commit `6d4b1f3`):
- `HasseWeil.HasMeromorphicContinuation`: `Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s`
- `WeierstrassCurve.Affine.NumberField.WeakBSD`: `∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point`
- `theorem weakBSD : NumberField.WeakBSD E` for `(E : Affine ℚ) [E.IsElliptic]`

Notes on definitions:
- `WeierstrassCurve.Affine ℚ`, `Module.finrank ℤ E.Point`, `WeierstrassCurve.LSeries`, and `meromorphicOrderAt` all come from Mathlib (`d13f23b`). No extra hypotheses are added beyond `[E.IsElliptic]`. Tate–Shafarevich (`Sha`) and strong BSD are not part of the statement.
- Mathlib's `Module.finrank` is `0` by convention for infinite-dimensional modules (a property of the canonical Formal Conjectures statement itself, ruled out mathematically by Mordell–Weil). OpenAI's internal `OAI/NumberTheory/BSD/Statement.lean` uses the cardinal `Module.rank` with an explicit `a : ℕ`, then converts via `Module.finrank_eq_of_rank_eq`.
- `lSeries_eq` links the internal L-function (`EllipticRank.IsLFunction`) to Mathlib's `E.LSeries` on `Re s > 3/2` via `RankCircuits.LT.modularity`.

## 3. Transitive import cone and default-target gap

- **BSD cone size:** 14,694 local modules, 2,088,968 lines (0 missing or unlisted local imports).
- **Default target gap:** No module imports `OAI.NumberTheory.BSD.WeakBSD`. The default target `OAI` (`OAI.lean`, 928 imports) has a transitive local closure of 130,833 modules and **does not include `WeakBSD`**. A default `lake build` therefore skips the BSD solution module unless `OAI.NumberTheory.BSD.WeakBSD` is targeted explicitly.
- **Directory breakdown inside the cone:** `BSD` (6,387 modules / 1,016,491 lines), `RankCircuits` (4,691 / 582,462), `EllipticRank` (2,124 / 214,770), `HeckeWeil` (840 / 121,578), `Transcendence` (482 / 132,129), `ShaFiniteness` (105 / 13,123), `ExtendedRiemannHypothesis` (59 / 8,275), plus 6 single modules.

### Largest transitive local closures (`leanchecker` OOM candidates)

| Transitive local closure | Module | Direct imports |
|---:|---|---:|
| 14,693 | `OAI/NumberTheory/BSD/WeakBSD.lean` | 5 |
| 14,598 | `OAI/NumberTheory/BSD/RADCOM.lean` | 4 |
| 14,597 | `OAI/NumberTheory/BSD/RADCOM/Join/Part24.lean` | 49 |
| 14,499 | `OAI/NumberTheory/BSD/RADCOM/Join/Part23.lean` | 68 |
| 14,264 | `OAI/NumberTheory/BSD/RADCOM/Join/Part22.lean` | 69 |
| 14,056 | `OAI/NumberTheory/BSD/RADCOM/Join/Part21.lean` | 70 |
| 13,868 | `OAI/NumberTheory/BSD/RADCOM/Join/Part20.lean` | 72 |
| 13,670 | `OAI/NumberTheory/BSD/RADCOM/Join/Part19.lean` | 66 |
| 13,431 | `OAI/NumberTheory/BSD/RADCOM/Join/Part18.lean` | 67 |
| 13,150 | `OAI/NumberTheory/BSD/RADCOM/Join/Part17.lean` | 62 |

Highest direct fan-in inside the cone: `RADCOM/Cat/Length/Product` (109), `RADCOM/Cat/Maps/TotalTensor` (101), `RADCOM/Cat/Length/Basic` (84).

## 4. Static escape-hatch scan (comment- and string-aware)

| Pattern | BSD cone (14,694 files) | Whole repo (235,903 files) |
|---|---:|---:|
| `sorry` | 0 | 639 (all in `ComparatorChallenges/`; 0 in `OAI/`) |
| `admit` tactic | 0 | 0 (186 identifier hits named `admit`) |
| `sorryAx` | 0 | 0 |
| custom `axiom` | 0 | 0 (96 raw hits, all in comments/docstrings) |
| `native_decide` | 0 | 0 |
| `@[implemented_by` / `@[extern` | 0 | 0 |
| `unsafe` | 0 | 1 (`lakefile.lean:329`, Lake build script) |
| `skipKernelTC` | 0 | 0 |
| `addDecl` / `Lean.addDecl` / `Environment.addDecl` | 0 | 40 (all outside the BSD cone) |
| `opaque` | 31 | 1,615 |
| `partial def` | 207 | 422 |
| `elab` / `elab_rules` | 27 | 743 |
| `macro` / `macro_rules` | 66 | 441 |
| `syntax` | 91 | 220 |
| `run_cmd` / `initialize` | 81 | 1,240 |
| `set_option` | 6,533 | 50,566 |

Notes:
- `opaque` and `partial def` are not kernel trust escapes by themselves (in the cone they are mainly sealing/choice wrappers and `MetaM` tactic helpers).
- `set_option allowUnsafeReducibility true` appears 98 times in the cone (all under `OAI/NumberTheory/EllipticRank/`) and 133 times repo-wide; it is an elaborator transparency option, not a kernel bypass.
- `lakefile.lean` (lines 171–182) sets `backward.isDefEq.respectTransparency false` and `backward.inferInstanceAs.wrap.reuseSubInstances false` on `OAI.NumberTheory.BSD.RADCOM` and `OAI.NumberTheory.BSD.RADCOM.Chase`, and `precompileModules := true` on `RADCOM.Chase`.

## 5. Implications for independent verification (`sorry-detect`)

Any independent kernel/comparator verification run of `openai/math` BSD needs:
1. Toolchain `leanprover/lean4:v4.34.1`, the ~60 pinned dependencies plus `patches/*-lean4341.patch`, and `comparator` / `lean4export` / `landrun`.
2. Explicit targeting of `OAI.NumberTheory.BSD.WeakBSD` (not the default `OAI` target).
3. Per-module replay reporting that marks any failed or out-of-memory module as `not_reached` with its exit code/signal—never as a pass—given the 14,693-module closure at `WeakBSD.lean`.
