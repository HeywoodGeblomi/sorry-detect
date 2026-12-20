# Read-only batch audit: all 463 `openai/math` Comparator challenges + Schanuel (`25d68c0`)

Date: 2026-12-20.  
Target: [`openai/math`](https://github.com/openai/math) at commit `25d68c071b4859f800ddbe07a3d51f37830104d2` (`"Merge pull request #10 from openai/codex/update-12-19"`, 2026-12-20 01:19:35 UTC).  
Companion note: [`notes/openai-math-bsd-25d68c0.md`](openai-math-bsd-25d68c0.md) (Weak BSD deep dive).

## Scope and non-claims

This note extends the `25d68c0` BSD audit to **every `ComparatorChallenges` manifest** in `openai/math`, with a deep dive on Schanuel's conjecture.

- **Verified here:** all 463 JSON manifests (638 target declarations), transitive local import cones across all 235,903 `.lean` files (41,549,300 lines), default-target `OAI` reachability, comment- and string-aware static trust-escape scanning, and source-level statement/definition comparison between challenge and solution files.
- **Not run here:** `lake build`, `leanchecker` kernel replay, `#print axioms`, or `comparator` elaborated-type checking. This note makes **no claim** that any proof compiles, passes kernel replay, or elaborates identically.

## 1. Batch scorecard

| Check | Result |
|---|---|
| Challenge manifests | **463** JSON files: 462 top-level `lean/ComparatorChallenges/*.json` plus nested `ComparatorChallenges/HodgeConjectureCMAbelianVarieties/main.json` |
| Target declarations listed | **638** (`theorem_names` + `definition_names`) |
| `permitted_axioms` | All 463 permit only `{propext, Classical.choice, Quot.sound}`. No challenge permits any other axiom. |
| `enable_nanoda` | `true` in **2** (`ArtinParabolicIntersections`, `TraceIdealTransportSupport`); `false` in 451; key absent in 10 (`EffectiveVojta`, `EffectiveZilberPink`, `KadisonRingrose`, `LocalSmoothing`, `MinimalFourTermException`, `PadicSchanuel`, `SharpHigherABC`, `TruncatedVojta`, `UnboundedVojta`, `UniversalTensorSquares`). |
| Non-empty `definition_names` | **1** (`ElementaryPositivity`, listing `OAI.elementaryPositivityWitness`); key absent in 6. |
| Extra manifest key | `SymmetricMahlerEquality` adds `solution_imports: ["OAI.Analysis.Mahler.Classification"]` (same as its `solution_module`). |
| `solution_module` / `challenge_module` on disk | 463 / 463 and 463 / 463; 0 missing local imports anywhere in `lean/`. |
| Default target `OAI` (`@[default_target] lean_lib OAI`) closure | 130,834 modules including `OAI.lean` (928 direct imports; 130,833 excluding the root). |
| Solutions **not** reached by default `OAI` | **73 of 463** manifests (68 distinct solution modules). No challenge module is in the default closure. |
| Union of all 463 solution cones | 213,278 modules / 37,382,787 lines (out of 235,903 files / 41,549,300 lines in `lean/`). |
| Static scan across all 463 solution cones | **0** `sorry`, **0** custom `axiom`, **0** `native_decide`, **0** `unsafe`, **0** `skipKernelTC`, **0** `implemented_by`, **0** `extern`. Every `admit` hit is an identifier named `admit`, not the tactic. The sole repo `unsafe` hit is in `lakefile.lean:329`. |
| `addDecl` (40 hits in 27 modules repo-wide) | All 40 fall in **4** solution cones: `ArithmeticHierarchy` (38), `Sunflower` (14), `ExactFourier` (14), `SmoothPoincareClearing` (2) (overlap via shared `BorderVNP` modules). |
| `set_option maxHeartbeats 0` | **3** cones: `SmoothPoincareClearing` (9), `FermatLastTheorem` (5), `Beal` (5). |
| `set_option allowUnsafeReducibility true` | **7** cones: `ShaFiniteness` (102), `ShaAV` (102), `BSD` (98), `MultitapeWeakETH` (18), `VPVNP` (13), `ArithmeticHierarchy` (13), `NearSquareRootMultiplication` (1). |
| `opaque` | Present in 55 cones (largest: `ContinuumCoulombHardness` with 1,429; `BSD` has 31; `Schanuel`/`PadicSchanuel` have 8 each). |
| Source-level target theorem signatures | All 638 targets appear exactly once in their solution cone. **593** are token-identical after whitespace/`_root_.`/universe/leading-`_` normalization; the remaining **45** differ only by namespace prefixes, renamed binders, notation, or `variable`-supplied binders. No added/dropped hypotheses or altered conclusions found at source level. |
| Challenge-file definitions vs solution cone | 11,747 definition-like declarations: 10,826 textually identical; 266 differ only in binder renaming, namespace prefixes, `omit`/`include`, explicit `@` instances, notation, or `variable` hoisting; 655 instances/anonymous decls checked by name presence. |

## 2. Schanuel deep dive

Manifest: `lean/ComparatorChallenges/Schanuel.json` (`challenge_module`: `ComparatorChallenges.Schanuel`, `solution_module`: `OAI.NumberTheory.Transcendence.Schanuel`, `theorem_names`: `["OAI.NumberTheory.Transcendence.schanuel"]`, `enable_nanoda`: `false`, `permitted_axioms`: `["propext", "Quot.sound", "Classical.choice"]`).

Source-level statement comparison:
- Challenge (`ComparatorChallenges/Schanuel.lean:40–41`, with `open scoped Real Complex` and `open IntermediateField`):
  ```lean
  theorem schanuel (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z) :
      n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))) := by
  ```
- Solution (`OAI/NumberTheory/Transcendence/Schanuel.lean:12–15`):
  ```lean
  theorem schanuel (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
      (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range z ∪ Set.range (Complex.exp ∘ z))) :=
    Schanuel.Conjecture.holds n z hz
  ```
Differences are limited to binder name (`h` vs `hz`), explicit `(n : Cardinal)` coercion, and opened `IntermediateField`/`Complex` notation. No hypothesis was added or dropped at source level; elaborated type equivalence was not checked.

| Item | `Schanuel` | `SchanuelDiscrepancies` | `PadicSchanuel` |
|---|---|---|---|
| Solution module | `OAI.NumberTheory.Transcendence.Schanuel` | `OAI.NumberTheory.Transcendence.Schanuel.Discrepancy` | `OAI.NumberTheory.Transcendence.PadicSchanuel.Theorem` |
| Cone modules (incl. root) | **5,985** | 5,985 | 6,306 |
| Cone lines | **1,409,585** | 1,409,660 | 1,471,550 |
| Reached by default `OAI` | no | no | no |
| `enable_nanoda` | `false` | `false` | absent |
| `sorry` / custom `axiom` / `native_decide` / `unsafe` / `addDecl` / `maxHeartbeats 0` / `allowUnsafeReducibility` | 0 each | 0 each | 0 each |
| `opaque` / `partial def` / `elab` | 8 / 81 / 33 | 8 / 81 / 33 | 8 / 81 / 33 |

Notes:
- Nothing imports `OAI.NumberTheory.Transcendence.Schanuel` directly, and neither it nor `Schanuel/Proof` is in the default `OAI` closure, so a default `lake build` skips Schanuel.
- Largest transitive local closures inside the Schanuel cone (dependencies only): `Schanuel.lean` (5,984), `Schanuel/Proof.lean` (5,983; 180 direct imports), `Proofs/JointPeriods.lean` (4,806; 127), `Proofs/ZetaAndCurvePeriods.lean` (4,298; 169), `Proofs/MixedTateExponentials.lean` (3,797; 28), `Proofs/CommonPeriodFields.lean` (3,665; 94), `Proofs/ComparisonAndMotives.lean` (3,173; 26), `Proofs/GeometricPeriodSystems.lean` (3,085; 17), `Proofs/GeometricPeriodFields.lean` (3,063; 374), `Proofs/ExponentialPi.lean` (1,726; 76).
- Related exponential cones (all skipped by default `OAI`): `FourExponentials` / `ComplexFourExponentials` (4,808 modules / 1,162,162 lines), `ExponentialPowers` / `TranscendentalExpExp` (808 / 225,270), `AlgebraicIndependenceEPi` / `AlgebraicIndependenceExpPi` (805 / 224,550).

## 3. Largest solution cones

| Manifest | Solution module | Cone modules | Cone lines | In default `OAI` |
|---|---|---:|---:|---|
| `HodgeConjectureCMAbelianVarieties/main.json` | `ComparatorChallenges.HodgeConjectureCMAbelianVarieties.Solution` | 33,170 | 2,690,380 | no |
| `ArithmeticHierarchy.json` | `OAI.Hierarchy.Strict` | 21,408 | 2,492,880 | no |
| `BSD.json` | `OAI.NumberTheory.BSD.WeakBSD` | 14,694 | 2,088,968 | no |
| `EffectiveZilberPink.json` | `OAI.AlgebraicGeometry.ZilberPink.EffectiveTheorems` | 13,809 | 2,607,642 | no |
| `ExactFourier.json` | `OAI.LinearAlgebra.FiniteFourier.Main` | 8,115 | 1,010,494 | no |
| `Sunflower.json` | `OAI.Combinatorics.Sunflower.FixedBase` | 7,272 | 885,263 | no |
| `PadicSchanuel.json` | `OAI.NumberTheory.Transcendence.PadicSchanuel.Theorem` | 6,306 | 1,471,550 | no |
| `Schanuel.json` | `OAI.NumberTheory.Transcendence.Schanuel` | 5,985 | 1,409,585 | no |
| `SchanuelDiscrepancies.json` | `OAI.NumberTheory.Transcendence.Schanuel.Discrepancy` | 5,985 | 1,409,660 | no |
| `MultitapeWeakETH.json` | `OAI.Computability.MultitapeWeakETH.NearRoot` | 5,571 | 801,040 | no |

## 4. Solutions skipped by default `OAI` (73 manifests)

`AlgebraicIndependenceEPi`, `AlgebraicIndependenceExpPi`, `ArithmeticHierarchy`, `BSD`, `Beal`, `BinaryEditLower`, `BoltzmannNonuniqueness`, `CKSBondiPenrose`, `ClassicalABC`, `ComplexFourExponentials`, `ComplexLogarithms`, `ContingencyTables`, `ContinuumCoulombHardness`, `CurvePeriodApproximation`, `CurvePeriodSubspace`, `DefocusingNLS`, `DukePrimeDegree`, `EditApproximation`, `EffectiveABC`, `EffectiveVojta`, `EffectiveZilberPink`, `EinsteinFour`, `ExactFourier`, `ExponentialPowers`, `ExtendedRiemannHypothesis`, `FalconerAllDimensions`, `FermatLastTheorem`, `FourExponentials`, `FunctionFieldBSD`, `GammaPassage`, `GaussianReplacement`, `GeneralMahler`, `HeckeArtin`, `Hirsch`, `HodgeConjectureCMAbelianVarieties/main`, `HoffmanBasis`, `InvariantIsing`, `KadisonSimilarity`, `LinearProgramming`, `LocalSmoothing`, `MatrixExponent`, `MinimalFourTermException`, `MultitapeWeakETH`, `NearSquareRootMultiplication`, `OrdinaryTwoPointCorrelations`, `OstmannComplete`, `PadicLogarithms`, `PadicSchanuel`, `PattersonFirstMoment`, `PiPolynomialApproximation`, `PlanarPacking`, `RecursivePotentials`, `RiemannZetaValues`, `Schanuel`, `SchanuelDiscrepancies`, `ShaAV`, `ShaFiniteness`, `SharpHigherABC`, `SmoothPoincare`, `SmoothPoincareClearing`, `StrongKadisonKastler`, `Sunflower`, `TateDivisorsSurface`, `TranscendentalExpExp`, `TriangularEnergy`, `TriangularGaussian`, `TruncatedVojta`, `UnboundedVojta`, `UniformGamma`, `VPVNP`, `VertexAlgebraNet`, `YamabeFamily`, `ZagierMZV`.

## 5. Implications for independent verification

1. **Explicit target lists are mandatory:** default `lake build` skips 73 of 463 solutions—including every top-10 largest cone (`Hodge CM`, `ArithmeticHierarchy`, `BSD`, `EffectiveZilberPink`, `Schanuel`)—and the repository's only CI workflow is `lock-prs.yml`.
2. **Per-module replay with explicit `not_reached` reporting:** the largest targets (33,170 and 21,408 modules) are 1.5×–2.3× the size of BSD (14,694), so any verifier needs per-module replay reporting that distinguishes a kernel pass from an OOM/unreached module.
3. **Narrower metaprogramming review surface:** source-level trust escapes are 0 across all 463 cones; follow-up review can focus on the 4 cones with `addDecl` metaprogramming, the 3 with `maxHeartbeats 0`, and compiled `comparator` + `nanoda` replay.
