# Pi-prefix witnesses

Kernel-checked Lean 4 proofs that four prefixes of the decimal expansion of
`π` are prime. Each theorem is

```lean
⌊Real.pi * (10 : ℝ) ^ (n - 1)⌋ = (P : ℤ) ∧ Nat.Prime P
```

for the `n`-digit integer `P`. There is no `sorry`, no `admit`, no
`native_decide`, and no new axiom. The pattern follows
[HeywoodGeblomi/cw-lean](https://github.com/HeywoodGeblomi/cw-lean): the
arithmetic that matters is reduced by the kernel (`decide +kernel` on
`Nat.powMod` and on the rational partial sums), and `#print axioms` is part
of the build.

This directory is a separate Lake package from `pi_primes/claims/` and from
the checker experiment at the repository root. It does not edit those files.

## What is proved

| digits | `P` | theorem | `#print axioms` |
|---|---|---|---|
| 1 | `3` | `PiPrimes.Witnesses.prefix_1` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `31` | `PiPrimes.Witnesses.prefix_2` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `314159` | `PiPrimes.Witnesses.prefix_6` | `[propext, Classical.choice, Quot.sound]` |
| 38 | `31415926535897932384626433832795028841` | `PiPrimes.Witnesses.prefix_38` | `[propext, Classical.choice, Quot.sound]` |

`Classical.choice` is in every one of these, including the primality-only
theorem `PiPrimes.Witnesses.prefix38_prime` and the floor-only theorem
`PiPrimes.Witnesses.prefix38_floor`. It is not an axiom added in this
package. `Real.pi` is defined with `Classical.choice`, and Mathlib's
`lucas_primality` (the Pratt step) also depends on it. `Quot.sound` is the
usual quotient axiom for the reals. Nothing else appears.

`#print axioms` is in `PiPrimes/Witnesses/Axioms.lean`.

## How the bounds and the primality proofs work

The 1-, 2-, and 6-digit floors use Mathlib's existing inequalities
`Real.pi_gt_three`, `Real.pi_lt_four`, `Real.pi_gt_d2`, `Real.pi_lt_d2`,
`Real.pi_gt_d6`, and `Real.pi_lt_d6` (`Mathlib.Analysis.Real.Pi.Bounds`,
about 20 digits). `Nat.Prime 3` is `Nat.prime_three`. `Nat.Prime 31` and
`Nat.Prime 314159` are Mathlib's `norm_num` prime extension, which is trial
division by `minFac` and produces a proof the kernel checks. `decide +kernel`
on `Nat.Prime 314159` is not used: that decidable instance tests every
integer below the candidate and overflows the kernel recursion limit.

Mathlib already proves Machin's identity

```lean
Real.four_mul_arctan_inv_5_sub_arctan_inv_239 :
  4 * arctan (5⁻¹) - arctan (239⁻¹) = π / 4
```

and the infinite series `Real.hasSum_arctan`. It does not prove a finite
remainder inequality. `PiPrimes/Witnesses/ArctanSeries.lean` supplies one:
the derivative of `arctan x` minus the degree-`n` Taylor partial sum is
`(-1)^n x^(2n) / (1 + x^2)`. For `0 < x`, an even number of terms is a
strict lower bound and an odd number is a strict upper bound. Thirty-two
and thirty-three terms of `arctan (1/5)`, and ten and eleven terms of
`arctan (1/239)`, put `π` strictly between

`31415926535897932384626433832795028841 / 10^37`

and the next rational of that denominator. Those partial sums are computed
by `Frac` (`PiPrimes/Witnesses/Frac.lean`), integer numerator and
denominator with gcd normalization, because `Rat.mul` is irreducible and the
`Field` instance on `Rat` is noncomputable, so neither reduces under
`decide +kernel`. The comparison of the resulting fractions is
`decide +kernel`.

Primality of the 38-digit prefix is a Pratt certificate on
`Nat.lucas_primality`. `scripts/gen_pratt.py` writes
`PiPrimes/Witnesses/Prime38.lean`. Each modular power is
`Nat.powMod`, which the kernel computes in `O(log exponent)` steps, and
`p - 1` is given as an explicit prime-power product. Leaves below 128 are
`decide +kernel` or Mathlib's named small primes. The certificate is
checked in Lean; the script only emits it.

## How to rebuild

Lean `4.35.0` (`lean-toolchain`), Mathlib `v4.35.0` (pinned in
`lakefile.toml`, manifest rev `56a005855ea17e0b0958f73ec801ae140b0a1679`).
Install [elan](https://github.com/leanprover/elan) if needed.

```bash
cd pi_primes/witnesses
lake update          # clones Mathlib on a fresh tree
lake exe cache get   # downloaded oleans; do not build Mathlib from source
bash scripts/build_witnesses.sh
```

`scripts/build_witnesses.sh` builds one module at a time and then runs

```bash
lake env lean PiPrimes/Witnesses/Axioms.lean
```

To regenerate the Pratt file (it does not check primality itself; Lean does):

```bash
python3 scripts/gen_pratt.py
```

## Build times

Sequential `lake build` of each module after deleting this package's own
`.olean` files, with Mathlib's cache already present. Host: the machine
that produced this commit, 2026-12-09. Toolchain `leanprover/lean4:v4.35.0`.
Times are wall-clock seconds and include Lake startup, so they are coarser
than the Lean process itself. A warm `lake build PiPrimes.Witnesses.Prefix38`
was about 2 seconds.

| module | seconds |
|---|---|
| `PiPrimes.Witnesses.Small` | 3 |
| `PiPrimes.Witnesses.Frac` | 1 |
| `PiPrimes.Witnesses.Pratt` | 2 |
| `PiPrimes.Witnesses.ArctanSeries` | 4 |
| `PiPrimes.Witnesses.Prime38` | 3 |
| `PiPrimes.Witnesses.Prefix38` | 3 |
| `PiPrimes.Witnesses.Axioms` | 3 |
| `PiPrimes` | 3 |
| total | 22 |

## Scaling

`pi_primes/SCALING.md` records how far `decide +kernel` gets past the
38-digit witness. The new pieces are a binary-split Machin sum
(`BinarySplit.lean`), balanced modular exponentiation (`ModExp.lean`), and
a proved Pocklington verifier (`Pocklington.lean`). `Pock40.lean` is a
40-digit prime on the default build. Larger certificates
(`Pock1000.lean`, `Pock2000.lean`) are checked by
`scripts/gen_pocklington.py` and are not imported by `PiPrimes.lean`.
Each certificate lives in its own namespace (`PiPrimes.Witnesses.Pock40`
and so on). The integrity job imports every module in this package at
once, and a shared name such as `pocklington_top` would be a duplicate
declaration.

Chudnovsky's series and Atkin–Morain ECPP are not formalized. The cube-root
BLS test is not formalized. The square-root Pocklington criterion is.
The binary-split rational is proved equal to the scaled Taylor sum; the
remaining identity with `altArctanSumR` is stated in `SCALING.md` and is
why no pi-prefix floor past 38 digits is claimed.

## Not proved here

Longer prefixes are out of scope for this certificate. The sources below
were read for this note. This package does not recheck those primality
claims.

[MathWorld, "Pi-Prime"](https://mathworld.wolfram.com/Pi-Prime.html) lists
the digit lengths `1, 2, 6, 38, 16208, 47577, 78073, 613373`, citing OEIS
[A060421](https://oeis.org/A060421), and says the list includes reported
probable primes. It attributes the 16208-digit probable prime to E. T.
Prothro (13 Dec 2001) and says R. Baillie reported a proof with PRIMO and
elliptic-curve primality proving (personal communication, 12 May 2026). It
lists 47577 digits (E. W. Weisstein, 1 Apr 2006), 78073 digits (E. W.
Weisstein, 13 Jul 2006), and 613373 digits (A. Bondrescu, 29 May 2016) as
probable primes, citing Havermann (2018).

[Wikipedia, "Pi prime"](https://en.wikipedia.org/wiki/Pi_prime) (read 9 Dec
2026) lists the 16208-digit prefix among the known primes and says Baillie
proved it in 2026, citing Prime Curios and FactorDB. It lists the
47577-digit, 78073-digit, and 613373-digit prefixes as probable primes and
says that, as of 2026, none of those three had been proved prime.

This repository proves only the four pi-prefix rows in the table above.
`Pock40.lean`, `Pock1000.lean`, and `Pock2000.lean` prove other primes by
Pocklington's criterion. They are not longer prefixes of π.

## Files

`SHA256SUMS` is the `sha256sum` listing of the sources in this package,
same two-space layout as cw-lean. It does not include `.lake/` or itself.
