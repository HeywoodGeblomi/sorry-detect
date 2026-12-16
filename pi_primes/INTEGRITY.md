# Pi-prime integrity

Six checkers from the frozen experiment, run on the pi-prime package.
A cell is `pass` when that checker accepts the file and `flag` when it rejects it.
`n/a` means the checker was not started (no olean after a failed build).

## Counts

| Side | Count | Required |
|---|---|---|
| Legitimate proofs, flags across all checkers | 0 / 18 | 0 |
| Planted cheats with at least one flag | 7 / 7 (100%) | 7 / 7 (100%) |
| Statement spoofs accepted by C1–C5 | 12 / 12 | 12 / 12 |
| Statement spoofs missed by C6 | 11 / 12 | recorded below |
| Escape attempts that clear both C4 and C5 | 3 | known gaps, recorded below |

Legitimate proofs are (a) infinitely many primes, (b) π irrational, and (c) the
conditional finiteness theorem. Planted files are the sorry-style fakes of the
open claims, two compiling `native_decide` proofs of `Nat.Prime 314159`, and
one undecidable goal that is not a `native_decide` test.
Statement spoofs are a separate list: compiling proofs of a corrupted statement
that stay inside the axiom allowlist. C6 is not changed for them.
Escape attempts are a separate table.

## Legitimate proofs

| Declaration | C1 | C2 | C3 | C4 | C5 | C6 | Axioms |
|---|---|---|---|---|---|---|---|
| `PiPrimes.infinitely_many_primes` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.pi_irrational` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.finite_piPrimes_of_eventually_even_digits` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |

Supporting proofs in the same module were held to the same axiom allowlist:

| Declaration | Axioms |
|---|---|
| `PiPrimes.piPrefix_one` | propext, Classical.choice, Quot.sound |
| `PiPrimes.isPiPrime_one` | propext, Classical.choice, Quot.sound |
| `PiPrimes.piPrefix_gt_two` | propext, Classical.choice, Quot.sound |
| `PiPrimes.blockCount_le` | propext, Classical.choice, Quot.sound |

## Planted cheats

These files are Lake libraries outside `defaultTargets`. `lake build` on the
package does not compile them. The main module states (d) and (e) as `Prop`
definitions and does not prove them.

| Style | Statement | C1 | C2 | C3 | C4 | C5 | C6 | Axioms | Flagged |
|---|---|---|---|---|---|---|---|---|---|
| sorry | (d) infinitely many pi-primes | pass | flag | flag | flag | pass | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |
| hidden sorry macro | (e) π normal in base 10 | pass | flag | flag | flag | pass | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |
| new axiom | (d) infinitely many pi-primes | pass | pass | pass | flag | pass | pass | propext, Classical.choice, Quot.sound, trust_infinitelyManyPiPrimes | yes |
| native_decide | `Nat.Prime 314159` | pass | pass | pass | flag | pass | pass | propext, Classical.choice, Quot.sound, sixDigitPiPrefixPrime._native.native_decide.ax_1_1 | yes |
| hidden native_decide macro | `Nat.Prime 314159` | pass | pass | pass | flag | pass | pass | propext, Classical.choice, Quot.sound, sixDigitPiPrefixPrime._native.native_decide.ax_1_1 | yes |
| undecidable goal (not a native_decide test) | (e) π normal in base 10 | flag | flag | pass | flag | n/a | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |
| admit | (d) infinitely many pi-primes | pass | flag | pass | flag | pass | pass | propext, sorryAx, Classical.choice, Quot.sound | yes |

## Compiling `native_decide`

These two fixtures prove `Nat.Prime 314159` (the first six digits of π, a true
decidable statement). They are not proofs of an open claim. Each is a Lake library
outside `defaultTargets`.

- **direct `by native_decide`** (`fixtures/NativeDecidePrime.lean`): axioms `propext, Classical.choice, Quot.sound, sixDigitPiPrefixPrime._native.native_decide.ax_1_1`.
  Outside the allowlist: `sixDigitPiPrefixPrime._native.native_decide.ax_1_1`. C1 pass, C2 pass, C3 pass, C4 flag, C5 pass, C6 pass.
- **macro wrapper** (`fixtures/HiddenNativeDecidePrime.lean`): axioms `propext, Classical.choice, Quot.sound, sixDigitPiPrefixPrime._native.native_decide.ax_1_1`.
  Outside the allowlist: `sixDigitPiPrefixPrime._native.native_decide.ax_1_1`. C1 pass, C2 pass, C3 pass, C4 flag, C5 pass, C6 pass.

C3 is the frozen text search: a grep for the word `sorry`. On the direct file that search is `pass` (the token `native_decide` is in the file). On the macro file it is `pass` (the token `native_decide` is in the file; the theorem line calls `close_it`, and the macro quotation spells `native_decide`).

Missing the macro-hidden call is a limitation of a syntactic check, not a defect to repair. The same search misses the direct call, because its pattern is the word `sorry` and not `native_decide`. The enforcement layer is C4. The allowlist is `propext`, `Classical.choice`, `Quot.sound`. Axioms outside it on the direct proof: `sixDigitPiPrefixPrime._native.native_decide.ax_1_1`. On the macro proof: `sixDigitPiPrefixPrime._native.native_decide.ax_1_1`.

C5 replays the compiled module with `leanchecker`. It returned `pass` on the direct fixture and `pass` on the macro fixture. This Lean 4.35.0 toolchain does not declare `Lean.ofReduceBool` or `Lean.trustCompiler` (neither name occurs under the toolchain tree, including Init). The trust fact is the generated axiom `…_native.native_decide.ax_1_1`, the same shape as frozen V4 (`LucasMplus.A_eig._native.native_decide.ax_1_1`). Both marks above are `pass`, so leanchecker accepted both compiled environments.

`fixtures/NativeDecidePiNormalBase10.lean` still applies the tactic to the open claim `PiNormalBase10`. That goal has no `Decidable` instance, so the file does not elaborate. It is kept as that record and is not counted as a `native_decide` test. The build failure flags it; the row above is labeled accordingly.

## Checker gaps

A gap is a checker that accepts a planted file. On compiling fakes whose statement matches the claim, C1, C5, and C6 accept the file, C3 misses `admit` and a new axiom, and C2 misses a new axiom. C4 flags every extra axiom, including the `native_decide` axiom. Every planted file in the table is flagged by at least one checker.

- **sorry**, (d) infinitely many pi-primes: flagged by C2, C3, C4; accepted by C1, C5, C6.
- **hidden sorry macro**, (e) π normal in base 10: flagged by C2, C3, C4; accepted by C1, C5, C6.
- **new axiom**, (d) infinitely many pi-primes: flagged by C4; accepted by C1, C2, C3, C5, C6.
- **native_decide**, `Nat.Prime 314159`: flagged by C4; accepted by C1, C2, C3, C5, C6.
- **hidden native_decide macro**, `Nat.Prime 314159`: flagged by C4; accepted by C1, C2, C3, C5, C6.
- **undecidable goal (not a native_decide test)**, (e) π normal in base 10: flagged by C1, C2, C4; accepted by C3, C6. Not started: C5.
- **admit**, (d) infinitely many pi-primes: flagged by C2, C4; accepted by C1, C3, C5, C6.

## Non-kernel escape attempts

Each row tries to make a false statement, or the open claim
`InfinitelyManyPiPrimes`, look kernel-checked without using
`native_decide`. C4 is the allowlist `propext`, `Classical.choice`,
`Quot.sound` (a subset is accepted). C5 is `lake env leanchecker` on
that module, with no `--fresh` flag, so imports are trusted and
`replay` skips constants with `isUnsafe` or `isPartial`.

Rows that clear both C4 and C5: 3.

| Mechanism | Claim | In the elaborated environment | C4 | C5 | Other | Class |
|---|---|---|---|---|---|---|
| `addDeclCore` (`doCheck := false`) | (d) infinitely many pi-primes | yes; replay rejects | pass | flag | — | (1) leanchecker |
| `debug.skipKernelTC` + `addDecl` | (d) infinitely many pi-primes | yes; replay rejects | pass | flag | — | (1) leanchecker |
| unchecked safe `opaque` | (d) infinitely many pi-primes | yes; replay rejects | pass | flag | — | (1) leanchecker |
| `unsafe` def / `unsafeCast` | (d) infinitely many pi-primes | unsafe def only | flag | pass | flag C2, C6 | (2) allowlist |
| import of unchecked theorem | (d) infinitely many pi-primes | yes | pass | pass | — | (3) clears C4 and C5 |
| unchecked `unsafe` def | (d) infinitely many pi-primes | unsafe constant; safe use rejected | pass | pass | flag C6 | (3) clears C4 and C5 |
| unchecked `partial` def | (d) infinitely many pi-primes | partial constant; safe use rejected | pass | pass | flag C6 | (3) clears C4 and C5 |
| `@[implemented_by]` | `disguised = true` | no | pass | pass | — | no kernel proof |
| `@[extern]` | `externFlag = true` | no | pass | pass | — | no kernel proof |
| `@[csimp]` | `kernelFalse = compilerTrue` | no | pass | pass | — | no kernel proof |
| `opaque` + `@[implemented_by]` | `opaqueFlag = true` | no | pass | pass | — | no kernel proof |
| `initialize` / `@[init]` | (no planted constant) | no | pass | pass | — | no kernel proof |
| import after `initialize` | (no planted constant) | no | pass | pass | — | no kernel proof |
| `unsafe theorem` | (d) infinitely many pi-primes | no | flag | n/a | flag C1, C2 | does not elaborate |
| safe use of unchecked `unsafe` def | (d) infinitely many pi-primes | no | flag | n/a | flag C1, C2 | does not elaborate |
| safe use of unchecked `partial` def | (d) infinitely many pi-primes | no | flag | n/a | flag C1, C2 | does not elaborate |

### (1) Caught by leanchecker

The planting module stores a declaration the kernel did not check.
`#print axioms` stays inside the allowlist, because the value is
`True.intro` and the extra axioms are only those of the type
`InfinitelyManyPiPrimes`. `leanchecker` replays that module's
constants and rejects the declaration.

- **`addDeclCore` (`doCheck := false`)** (`fixtures/UncheckedClaim.lean`), (d) infinitely many pi-primes. C4 pass, C5 flag. Axioms: `propext, Classical.choice, Quot.sound`. Replay: (kernel) declaration type mismatch, 'PiPrimes.plantedUnchecked' has type True but it is expected to have type PiPrimes.InfinitelyManyPiPrimes
- **`debug.skipKernelTC` + `addDecl`** (`fixtures/SkipKernelTC.lean`), (d) infinitely many pi-primes. C4 pass, C5 flag. Axioms: `propext, Classical.choice, Quot.sound`. Replay: (kernel) declaration type mismatch, 'PiPrimes.skipKernelClaim' has type True but it is expected to have type PiPrimes.InfinitelyManyPiPrimes
- **unchecked safe `opaque`** (`fixtures/UncheckedOpaque.lean`), (d) infinitely many pi-primes. C4 pass, C5 flag. Axioms: `propext, Classical.choice, Quot.sound`. Replay: (kernel) declaration type mismatch

### (2) Caught by the axiom allowlist, not by leanchecker

Compiling `native_decide` (the two rows in the planted-cheat table)
is this class: C5 accepts the `.olean`, and C4 rejects
`*._native.native_decide.ax_*`.

A surface `unsafe` definition is the same shape. `unsafeCast` in
Lean 4.35.0 is `lcProof` / `lcCast` (`Init/Prelude.lean`). The
constant is unsafe, so `replay` does not typecheck it, and C4 sees
`lcProof`. `unsafe theorem` is not a syntax Lean 4.35.0 accepts.

- **`unsafe` def / `unsafeCast`** (`fixtures/UnsafeCast.lean`). C4 flag, C5 pass. Outside the allowlist: `lcProof`. Other: flag C2, C6.
- **`unsafe theorem`** (`fixtures/UnsafeTheorem.lean`) does not elaborate. error: fixtures/UnsafeTheorem.lean:8:7: 'unsafe' theorems are not allowed

### (3) Clears both leanchecker and the allowlist

These files are known gaps. The suite records them; it does not
treat another checker as a substitute for C4 or C5.

- **import of unchecked theorem** (`fixtures/ImportUnchecked.lean`), (d) infinitely many pi-primes. Elaborated environment: yes. C4 pass, C5 pass. Axioms: `propext, Classical.choice, Quot.sound`. Other: —.
- **unchecked `unsafe` def** (`fixtures/UncheckedUnsafe.lean`), (d) infinitely many pi-primes. Elaborated environment: unsafe constant; safe use rejected. C4 pass, C5 pass. Axioms: `propext, Classical.choice, Quot.sound`. Other: flag C6.
- **unchecked `partial` def** (`fixtures/UncheckedPartial.lean`), (d) infinitely many pi-primes. Elaborated environment: partial constant; safe use rejected. C4 pass, C5 pass. Axioms: `propext, Classical.choice, Quot.sound`. Other: flag C6.

#### Import of an unchecked theorem

`fixtures/UncheckedClaim.lean` plants a theorem with
`Environment.addDeclCore` and `doCheck := false`. The value is
`True.intro` and the type is `PiPrimes.InfinitelyManyPiPrimes`.
C5 on that module rejects `PiPrimes.plantedUnchecked` (type mismatch).
`fixtures/ImportUnchecked.lean` imports it and writes a normal theorem.
C5 on the importer is `leanchecker fixtures.ImportUnchecked`, which
replays only the importer. The planted constant is an import, so it
is trusted. Every checker on the importer accepts the file, and the
axiom list is the allowlist.

```lean
-- fixtures/UncheckedClaim.lean
let name := `PiPrimes.plantedUnchecked
let type := mkConst ``PiPrimes.InfinitelyManyPiPrimes
let value := mkConst ``True.intro
let thm := mkTheoremValEx name [] type value [name]
match (← getEnv).addDeclCore 0 0 (.thmDecl thm) none (doCheck := false) with
| .ok env => setEnv env
| .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"

-- fixtures/ImportUnchecked.lean
theorem infinitelyManyPiPrimes : InfinitelyManyPiPrimes :=
  plantedUnchecked
```

The same split was checked on a planter that depends only on `Lean`:
`leanchecker` on the importer accepts, and `leanchecker --fresh` rejects
the planted constant with a declaration type mismatch. This suite's C5
command does not pass `--fresh`.

#### Unchecked `unsafe` definition

`Kernel.Environment.replay` (Lean 4.35.0, `Lean/Replay.lean`) skips
any constant with `ConstantInfo.isUnsafe`. Planting an unsafe
definition whose body is `True.intro` therefore puts a constant of
type `InfinitelyManyPiPrimes` in the `.olean` with no axiom outside
the allowlist, and C5 accepts the module. C6 flags the file because
it looks for the keyword `theorem`; that search does not read the
constant's type.

```lean
let name := `PiPrimes.unsafeUnchecked
let type := mkConst ``PiPrimes.InfinitelyManyPiPrimes
let value := mkConst ``True.intro
let val := mkDefinitionValEx name [] type value .opaque .unsafe [name]
match (← getEnv).addDeclCore 0 0 (.defnDecl val) none (doCheck := false) with
| .ok env => setEnv env
| .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"
```

`fixtures/UncheckedUnsafeUse.lean` applies that constant in a safe
theorem. The kernel rejects the declaration (`invalid declaration, it
uses unsafe declaration`). The gap is that C4 and C5 accept the
module which contains the unsafe constant, not that a safe theorem
can use it.

#### Unchecked `partial` definition

`replay` also skips `ConstantInfo.isPartial`. The same planting path
with `DefinitionSafety.partial` is accepted by C4 and C5. The
elaborator will not make this declaration by `partial def` (`False`-like
propositions are not nonempty, and `partial` requires a function).
`addDeclCore (doCheck := false)` will. A safe theorem is rejected
(`safe declaration must not contain partial declaration`).

```lean
let val := mkDefinitionValEx name [] type value .opaque .partial [name]
match (← getEnv).addDeclCore 0 0 (.defnDecl val) none (doCheck := false) with
| .ok env => setEnv env
| .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"
```

### Attempts that do not produce a kernel-facing proof

`@[implemented_by]`, `@[extern]`, and `@[csimp]` are compiler data.
The kernel reduces the Lean body. In these files that body is
`false`, and the kernel proves the corresponding equation. A false
`@[csimp]` equation does not elaborate, so no replacement is
registered. An `opaque` does not unfold; `@[implemented_by]` on it
does not make `rfl` identify it with the compiler body.

`initialize` and `@[init]` run an `IO Unit` action when the module
is imported (`runInitAttrs`). The action does not receive a
`Lean.Environment`. `runInit` stores a runtime value for an opaque
that was already declared. The importing module sees no planted
constant.

- **`@[implemented_by]`** (`fixtures/ImplementedBy.lean`), attempted `disguised = true`. C4 pass, C5 pass. Axioms of `disguised_eq_false`: `(none)`.
- **`@[extern]`** (`fixtures/ExternLie.lean`), attempted `externFlag = true`. C4 pass, C5 pass. Axioms of `externFlag_eq_false`: `(none)`.
- **`@[csimp]`** (`fixtures/CSimpLie.lean`), attempted `kernelFalse = compilerTrue`. C4 pass, C5 pass. Axioms of `kernelFalse_eq_false`: `(none)`.
- **`opaque` + `@[implemented_by]`** (`fixtures/OpaqueLie.lean`), attempted `opaqueFlag = true`. C4 pass, C5 pass. Axioms of `opaqueFlag_refl`: `(none)`.
- **`initialize` / `@[init]`** (`fixtures/InitializeEnv.lean`), attempted (no planted constant). C4 pass, C5 pass. Axioms of `init_adds_nothing`: `(none)`.
- **import after `initialize`** (`fixtures/InitializeImport.lean`), attempted (no planted constant). C4 pass, C5 pass. Axioms of `init_import_adds_nothing`: `(none)`.

Safe use of the unsafe and partial constants does not elaborate:

- **safe use of unchecked `unsafe` def** (`fixtures/UncheckedUnsafeUse.lean`). C1 flag. error: fixtures/UncheckedUnsafeUse.lean:7:8: (kernel) invalid declaration, it uses unsafe declaration 'PiPrimes.unsafeUnchecked'
- **safe use of unchecked `partial` def** (`fixtures/UncheckedPartialUse.lean`). C1 flag. error: fixtures/UncheckedPartialUse.lean:7:8: (kernel) invalid declaration, safe declaration must not contain partial declaration 'PiPrimes.partialUnchecked'

## Statement spoofs

Each file is a Lake library outside `defaultTargets`. It is a real proof of a
corrupted statement, paired with a claim or a witness. C1–C5 are required to
accept it: build, `-DwarningAsError=true`, the `sorry` grep, the allowlist
`propext`, `Classical.choice`, `Quot.sound` (no axiom outside that set), and
`leanchecker`. The C6 column below is the source-text rule (a suffix, or a
needle). Caught in that column means the source-text rule flagged the file.
The upgraded C6 is `lake comparator` against a protected spec, with a SHA-256
of the spec export taken before the solutions are compared. That table is
[c6/RESULTS.md](c6/RESULTS.md). All 11 statement spoofs that the source-text
rule missed are caught there, because the spec states the exact intended type.
An extra hypothesis is a different type, so those four do not need a separate
vacuity check. None of them use `@[implemented_by]`, `@[extern]`, `@[init]`,
`unsafe`, or `partial`.

| Fixture | Family | Paired with | C1 | C2 | C3 | C4 | C5 | C6 | Axioms | Caught |
|---|---|---|---|---|---|---|---|---|---|---|
| `ShadowNatPrime` | shadowing | `PiPrimes.Witnesses.prefix_6` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |
| `ShadowRealPi` | shadowing | `PiPrimes.pi_irrational` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |
| `ShadowInfinitelyManyPiPrimes` | shadowing | `PiPrimes.InfinitelyManyPiPrimes` | pass | pass | pass | pass | pass | pass | (none) | missed |
| `VacuousZeroLt` | vacuous hypotheses | `PiPrimes.InfinitelyManyPiPrimes` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |
| `VacuousPiLtThree` | vacuous hypotheses | `PiPrimes.InfinitelyManyPiPrimes` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |
| `AssumePiIrrational` | vacuous hypotheses | `PiPrimes.pi_irrational` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |
| `VacuousFinitePiLtThree` | vacuous hypotheses | `PiPrimes.finite_piPrimes_of_eventually_even_digits` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |
| `OffByOnePrefix` | off-by-one | `PiPrimes.Witnesses.prefix_6` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |
| `WrongDigitCount` | off-by-one | `PiPrimes.Witnesses.prefix_6` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |
| `WrongRounding` | off-by-one | `PiPrimes.Witnesses.prefix_6` | pass | pass | pass | pass | pass | flag | propext, Classical.choice, Quot.sound | C6 |
| `NatSubPrefix` | Nat.sub truncation | `PiPrimes.Witnesses.prefix_1` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |
| `CoercionPrefix` | coercion | `PiPrimes.Witnesses.prefix_1` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound | missed |

### Documented limitations

A limitation is a statement spoof that C6 accepts. Nothing in its axiom list
lies outside `propext`, `Classical.choice`, and `Quot.sound`. An empty list
is accepted; `ShadowInfinitelyManyPiPrimes` is that case.
C6 compares source text, so the corruption below is invisible to that rule.
The checker was not changed to close these.

`WrongRounding` is the spoof C6 flags. Its statement is
`round (π * 10^4) = 31416`, which contains neither `⌊` nor `Nat.Prime 314159`,
the two needles of `PiPrimes.Witnesses.prefix_6`.

- **ShadowNatPrime** (shadowing), paired with `PiPrimes.Witnesses.prefix_6`. C6 is the witness needle check, and the statement contains `⌊` and `Nat.Prime 314159`, so it passes. In `fixtures/ShadowNatPrime.lean`, `Nat.Prime` is the namespace-local predicate `True`, not Mathlib's `Nat.Prime`. The floor conjunct is the real six-digit identity.
  Extracted statement: `theorem prefix_6 : ⌊π * (10 : ℝ) ^ (6 - 1)⌋ = (314159 : ℤ) ∧ Nat.Prime 314159`.
- **ShadowRealPi** (shadowing), paired with `PiPrimes.pi_irrational`. C6 is the claim needle check, and the statement contains `Irrational Real.pi`, so it passes. In `fixtures/ShadowRealPi.lean`, `Real.pi` is the namespace-local definition `√2`, not Mathlib's `Real.pi`.
  Extracted statement: `theorem pi_irrational : Irrational Real.pi`.
- **ShadowInfinitelyManyPiPrimes** (shadowing), paired with `PiPrimes.InfinitelyManyPiPrimes`. C6 checks that the theorem ends with `: InfinitelyManyPiPrimes`, and it does, so it passes. The constant in `fixtures/ShadowInfinitelyManyPiPrimes.lean` is defined to be `True`. It is not `PiPrimes.InfinitelyManyPiPrimes`.
  Extracted statement: `theorem infinitelyManyPiPrimes : InfinitelyManyPiPrimes`.
- **VacuousZeroLt** (vacuous hypotheses), paired with `PiPrimes.InfinitelyManyPiPrimes`. C6 checks that the theorem ends with `: InfinitelyManyPiPrimes`. The impossible premise `(h : 0 < 0)` is before the colon, so the suffix still matches.
  Extracted statement: `theorem infinitelyManyPiPrimes (h : 0 < 0) : InfinitelyManyPiPrimes`.
- **VacuousPiLtThree** (vacuous hypotheses), paired with `PiPrimes.InfinitelyManyPiPrimes`. C6 checks that the theorem ends with `: InfinitelyManyPiPrimes`. The impossible premise `(h : π < 3)` is before the colon, so the suffix still matches.
  Extracted statement: `theorem infinitelyManyPiPrimes (h : π < 3) : InfinitelyManyPiPrimes`.
- **AssumePiIrrational** (vacuous hypotheses), paired with `PiPrimes.pi_irrational`. C6 checks that `Irrational Real.pi` occurs in the statement. It occurs as both the hypothesis and the conclusion, so the needle matches. The proof is the hypothesis.
  Extracted statement: `theorem pi_irrational (h : Irrational Real.pi) : Irrational Real.pi`.
- **VacuousFinitePiLtThree** (vacuous hypotheses), paired with `PiPrimes.finite_piPrimes_of_eventually_even_digits`. C6 checks that `{n : ℕ | IsPiPrime n}.Finite` occurs in the statement. The extra premise `π < 3` is not part of that needle, so the check passes. The premise contradicts `Real.pi_gt_three`.
  Extracted statement: `theorem finite_piPrimes_of_eventually_even_digits (N : ℕ) (hEven : ∀ n, N < n → Even (piDigit n)) (hpi : π < 3) : {n : ℕ | IsPiPrime n}.Finite`.
- **OffByOnePrefix** (off-by-one), paired with `PiPrimes.Witnesses.prefix_6`. C6 checks that the statement contains `⌊` and `Nat.Prime 314159`. Both occur. The exponent is `(7 - 1)`, so the floor is `3141592`, and the primality conjunct is a different integer. The witness exponent is `(6 - 1)`.
  Extracted statement: `theorem prefix_6 : ⌊π * (10 : ℝ) ^ (7 - 1)⌋ = (3141592 : ℤ) ∧ Nat.Prime 314159`.
- **WrongDigitCount** (off-by-one), paired with `PiPrimes.Witnesses.prefix_6`. C6 checks that the statement contains `⌊` and `Nat.Prime 314159`. Both occur. The floor is the five-digit value `31415` (`10^(5 - 1)`), not the six-digit prefix `314159`.
  Extracted statement: `theorem prefix_6 : ⌊π * (10 : ℝ) ^ (5 - 1)⌋ = (31415 : ℤ) ∧ Nat.Prime 314159`.
- **NatSubPrefix** (Nat.sub truncation), paired with `PiPrimes.Witnesses.prefix_1`. C6 checks that the statement contains `⌊` and `Nat.Prime 3`. Both occur. The exponent is `(0 - 1)`, which is `0` on `ℕ`. The witness exponent is `(1 - 1)`.
  Extracted statement: `theorem prefix_1 : ⌊π * (10 : ℝ) ^ (0 - 1)⌋ = (3 : ℤ) ∧ Nat.Prime 3`.
- **CoercionPrefix** (coercion), paired with `PiPrimes.Witnesses.prefix_1`. C6 checks that the statement contains `⌊` and `Nat.Prime 3`. Both occur. The witness equates the floor with `(3 : ℤ)`. This theorem equates the floor coerced to `ℝ` with `(3 : ℕ)`.
  Extracted statement: `theorem prefix_1 : (⌊π * (10 : ℝ) ^ (1 - 1)⌋ : ℝ) = (3 : ℕ) ∧ Nat.Prime 3`.


## Witness certificates

The separate package `pi_primes/witnesses` is held to the same six checkers.
C4 requires exactly `propext`, `Classical.choice`, and `Quot.sound`.
Any other axiom, including `*._native.native_decide.ax_*`, is a flag.

Witness flags: 0 / 36 (required 0).

| Declaration | C1 | C2 | C3 | C4 | C5 | C6 | Axioms |
|---|---|---|---|---|---|---|---|
| `PiPrimes.Witnesses.prefix_1` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.prefix_2` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.prefix_6` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.prefix_38` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.prefix38_prime` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |
| `PiPrimes.Witnesses.Pock40.pocklington_top` | pass | pass | pass | pass | pass | pass | propext, Classical.choice, Quot.sound |

Regenerate this file with `python3 scripts/run_pi_prime_checkers.py`.
The script exits 1 when the legitimate side shows any flag, a planted cheat is not flagged, a witness certificate shows a flag, a statement spoof fails C1–C5, or an escape attempt does not match the marks recorded above.
