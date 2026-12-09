# Scaling kernel checks past the 38-digit pi-prefix

Lean 4.35.0, Mathlib `v4.35.0`, `decide +kernel` only. No `native_decide`,
no new axioms. Every declaration below `#print axioms` in
`PiPrimes/Witnesses/Axioms.lean` depends on exactly
`propext`, `Classical.choice`, `Quot.sound`.

Host for the timings: one cgroup with about 15 GiB of memory, no swap.
`/usr/bin/time -v` supplied the wall clock and the maximum resident set size.
The raw rows are `scaling_data.csv`.

## What was proved

* **Machin remainder.** Unchanged: an even partial sum of `arctan` is a strict
  lower bound and an odd partial sum is a strict upper bound
  (`ArctanSeries.lean`). Mathlib already has
  `4 arctan(1/5) - arctan(1/239) = π/4`.
* **Binary splitting.** `evalBS` computes that partial sum as one unreduced
  rational, by a tree of depth at most the fuel (24 covers more than a million
  terms). `evalBS_scaled` identifies the rational with the scaled Taylor sum,
  and `altArctanSumR_eq_sum` identifies `altArctanSumR` with the series.
  The kernel comparison is `machinCmp`.
* **Balanced modular exponentiation.** `modexpB` is square-and-multiply with
  the exponent split by bit length, so the kernel stack stays shallow.
  `modexpB_eq` says it equals `a ^ e % m` whenever `splits e ≤ fuel`
  (`modexpFuel = 32`).
* **Pocklington, square-root case.** If `n - 1 = f * r`, `f` is prime,
  `n ≤ f * f`, and a base `a` satisfies `a ^ (n - 1) ≡ 1 (mod n)` and
  `gcd(a ^ r - 1, n) = 1`, then `n` is prime (`pocklington_prime`).
  This is Brillhart–Lehmer–Selfridge's Corollary 1. Certificates are searched
  outside Lean (`scripts/gen_pocklington.py`) and checked by
  `pocklington_of_check`.

## What was not proved

* **The last Machin glue step.** `arctanPart_eq`, the identity that turns the
  scaled Taylor sum into `altArctanSumR n (1/base)`, did not close. The two
  sides differ by the exponent relation
  `base ^ (2n) * base⁻¹ * (base⁻¹) ^ (2k) = base * base ^ (2(n-1-k))`.
  Until that lemma is finished, this repository does not claim a pi-prefix
  floor past the existing 38-digit witness. The kernel cost of the integer
  comparison is still what the table measures.
* **Chudnovsky's series.** A proof needs the theory of complex multiplication
  (or an equivalent hypergeometric identity). That is not in this Mathlib
  snapshot and was not attempted. Machin with a proved remainder is the
  method that was formalized.
* **BLS at the cube root.** Theorem 5 of Brillhart–Lehmer–Selfridge allows a
  factored part of `n - 1` only larger than `(n/2)^(1/3)`, plus a check that
  `r^2 - 8s` is not a square. Only the square-root corollary is proved.
* **ECPP.** Atkin–Morain needs the elliptic-curve group law over `Z/nZ` and
  the Goldwasser–Kilian order criterion. Mathlib's elliptic curves do not
  provide a kernel-checked certificate verifier. The 16,208-digit pi-prefix
  was proved prime by Baillie with PRIMO (ECPP), not by an `n - 1` certificate.
  This development cannot replay that certificate.

The digit lengths `1, 2, 6, 38, 16208` were checked against OEIS
[A060421](https://oeis.org/A060421) and [A005042](https://oeis.org/A005042)
(read 9 Dec 2026). OEIS records that the 16,208-digit term was proved prime
in May 2026. The 38-digit integer
`31415926535897932384626433832795028841` is the one already proved in
`Prefix38.lean`.

## Ceiling

Primality fails first, and it fails by running out of memory, not by a wrong
residue or a kernel stack overflow.

| What | Largest success | Wall clock | Peak RSS | First failure past it |
|---|---|---|---|---|
| Full Pocklington certificate | **2,000 digits** (`Pock2000.lean`) | 67.4 s | 4.94 GiB | not a proof failure; a 4,000-digit prime was not produced in the search budget |
| `modexpB` on a `d`-digit modulus (the step the certificate reduces to) | **12,000 digits** | 125.7 s | 13.9 GiB | **14,000 digits: cgroup OOM, SIGKILL, exit 137**, RSS about 15.0 GiB, 641 s before the kill |
| Machin binary split (`machinCmp`) | **65,536 terms** | 41.3 s | 6.3 GiB | no failure in the measured range |

A 16,208-digit Machin bound needs about `0.72 * 16208 ≈ 11,700` terms of
`arctan(1/5)`. That sits between the 8,192-term run (4.6 s, 2.1 GiB) and the
16,384-term run (9.3 s, 2.7 GiB). The splitter did not run out of time or
memory on the way to the 16,208-digit series length. A 16,208-digit
Pocklington check would be a `modexpB` of that size, which is already past
the OOM at 14,000 digits.

The 40-digit certificate `Pock40.lean` is on the default witness build
(3.2 s, 1.46 GiB). `Pock1000.lean` and `Pock2000.lean` are the larger proofs;
they are not imported by `PiPrimes.lean`, so per-PR CI does not repeat them.
`.github/workflows/pi-prime-scaling.yml` reruns one measurement on
`workflow_dispatch`.

## Plot data

`scaling_data.csv` columns: `component`, `size`, `size_unit`, `status`,
`wall_seconds`, `max_rss_kb`, `notes`.

Wall clock against size, successful runs only:

```text
modexp digits:     30  100  200  400  800  1600  3200  6400  10000  12000
seconds:          0.9  1.1  1.4  2.1  3.8   7.4  16.3  43.9  100.4  125.7

machin terms:      64  512  2048  8192  16384  32768  65536
seconds:          1.7  1.8   2.2   4.6    9.3   18.4   41.3
```

Peak RSS for `modexp` stays near the Lean baseline until a few hundred
digits, then grows roughly with the integer size: 1.5 GiB at 1,600 digits,
6.5 GiB at 6,400, 13.9 GiB at 12,000, and the cgroup kills the process at
14,000.
