# Read-only kernel and axiom audit: `ProjectDXAI/math` Paper I Lean bundle (`90c2034`)

Date: 2026-12-21.  
Target: [`ProjectDXAI/math`](https://github.com/ProjectDXAI/math) at commit `90c20341af4135a6697b6f724f7ae5a78be4beb4` (`"Add Paper V (Amnesic Orchestration) with standalone vector figures and update index"`, 2026-12-18 11:24:55 -0600).  
Paper: [arXiv:2612.29654v1](https://arxiv.org/abs/2612.29654v1), *Division-Free Resultants, All-Density Modular Subset-Sum, and Algebraic Syzygies on Elliptic Curves*, T. J. Barton (DX Research Group), submitted 2026-12-17.  
Tooling: `sorry-detect` at `0477ccc723d74e7de989f0561eabe9b8700f9efd`; Lean `v4.37.0` (commit `8ace68f13a4e`).

## Bottom line

- **Kernel-clean.** All 11 standalone Lean 4.37.0 modules of Paper I replay under bare `lean` `v4.37.0` with exit 0. Across their 2,032 theorems, `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`: **0 `sorryAx`, 0 custom axioms, 0 `native_decide` / `Lean.ofReduceBool`**, and 0 `import` lines. `sorry-detect` `0477ccc` returns `pass` (exit 0) on `Sections70.lean` and `ProofSigned.lean`, with C1–C5 all `pass`.
- **None of the three headline Semaev claims is proved in Lean.** The 18-term quartic `Q_4` and the exact rank `68 < 70` of `f_6(3|3)` are checked by the Python verifier `verifiers/verify_flagship_certificates.py` (sympy identities plus 82×82 evaluation matrices over `p_31` and `p_secp`). The Kronecker rank `5 · 3^(m−1)` is a prose proof (Theorem 4.2) that cites Alder–Strassen. No module in the bundle mentions `Q_4`, Kronecker rank, or Alder–Strassen.
- **Two accounting slips in the paper's Lean table** (Section 3): `CurveSections.lean` duplicates the first 3,506 lines of `Sections70.lean`, so 280 of the 2,032 theorems are counted twice; and the claimed `2,015 / 2,032` empty axiom footprints measure as `1,937 / 2,032`. Both are reporting errors. Neither is a soundness defect.

## Scope and non-claims

This note records a **read-only kernel, axiom, and claim-to-code audit** of the 11 Paper I modules in `lean_bundle/` at `90c2034`.

- **Verified here:** file identity against the `90c2034` git tree, `sorry-detect` C1–C5 on two modules wrapped as minimal Lake packages, bare-kernel replay of all 11 modules, `#print axioms` on every one of the 2,032 theorems, the byte-identity check between `CurveSections.lean` and the prefix of `Sections70.lean`, a re-run of `verify_flagship_certificates.py`, and a source-level check of which Semaev statements the Lean files contain.
- **Not checked here:** whether each Lean statement expresses the mathematical claim its docstring or the paper attaches to it (no statement-level comparator), the mathematical correctness of the prose proofs, and the 7 modules of Papers II and III elsewhere in `lean_bundle/`. A Python verifier passing is computational evidence, not a kernel proof.

## 1. Snapshot and toolchain

- The 11 Paper I modules are the 7 top-level `lean_bundle/*.lean` files plus the 4 files in `lean_bundle/companions/`. Their working-tree contents match the `90c2034` blobs, and the clone is clean.
- They total **25,961 lines** and **2,032 `theorem` declarations** (0 `lemma`), matching the paper's totals. They contain 0 `import` lines, 0 `axiom` declarations, and 0 `native_decide`. The only `sorry`-family token is the word `sorryAx` inside a comment at `DXRG_Flagship_ZeroAxiom_Core.lean:10`.
- The repository is not a Lake package: there is no `lakefile` or `lean-toolchain`, and the README's replay recipe calls bare `lean` on each file.

## 2. `sorry-detect` `0477ccc` on `Sections70.lean` and `ProofSigned.lean`

`lean_integrity.py` checks one Lake package, so each file was copied **unmodified** into a minimal Lake wrapper: a `lakefile.toml` with one `lean_lib`, `lean-toolchain` = `leanprover/lean4:v4.37.0`, and a `lake-manifest.json` with `packages: []`. `cmp` confirms each wrapped copy is byte-identical to the upstream file.

```bash
python3 scripts/lean_integrity.py --package sd-pkg-sections70   --json sd-sections70.json   --report-dir sd-sections70-report
python3 scripts/lean_integrity.py --package sd-pkg-proofsigned --json sd-proofsigned.json --report-dir sd-proofsigned-report
```

C5 ran as the default per-module `leanchecker` replay (`--c5 leanchecker`).

| Module | Exit | Status | Elapsed (original / re-run) | Declarations checked | C1 build | C2 warnings as errors | C3 `sorry`/`admit` | C4 axioms | C5 `leanchecker` | `flags` | `not_reached` |
|---|---:|---|---|---:|---|---|---|---|---|---|---|
| `Sections70` | 0 | `pass` | 46.0 s / 82.5 s | 3,279 | pass | pass | pass | pass | pass | `[]` | `[]` |
| `ProofSigned` | 0 | `pass` | 5.9 s / 9.9 s | 749 | pass | pass | pass | pass | pass | `[]` | `[]` |

Axiom histograms over **all declarations** (not only theorems), identical in the original run and the re-run:

| Module | `(none)` | `propext` | `Classical.choice` |
|---|---:|---:|---:|
| `Sections70` | 3,174 | 57 | 48 |
| `ProofSigned` | 739 | 10 | 0 |

Both runs report `gap_import_unchecked: false` and allowlist `propext, Classical.choice, Quot.sound` with no extra axioms.

## 3. Bare Lean `v4.37.0` replay of all 11 modules, per-theorem axiom footprints

Each file was replayed unmodified with `elan run leanprover/lean4:v4.37.0 lean FILE`. Then a copy of each file with `#print axioms` appended for every `theorem` (namespace-qualified) was run. The appended prints agree with the files' own `#print axioms` output wherever both exist, with 0 conflicts. The "Paper Table 5" column quotes the paper's *Kernel Axiom Profile*.

| Module | Lines | Theorems | Replay exit | `[]` empty | `[Classical.choice]` | `[propext]` | `[propext, Classical.choice, Quot.sound]` | Paper Table 5 |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `Sections70.lean` | 9,668 | 679 | 0 | 638 | 41 | 0 | 0 | All 679 `[]` (empty) |
| `CurveSections.lean` | 3,506 | 280 | 0 | 257 | 23 | 0 | 0 | All 280 `[]` (empty) |
| `ProofSigned.lean` | 3,017 | 207 | 0 | 207 | 0 | 0 | 0 | All 207 `[]` (empty) |
| `companions/IntegralSLP.lean` | 2,940 | 295 | 0 | 295 | 0 | 0 | 0 | All 295 `[]` (empty) |
| `companions/Resultant.lean` | 2,793 | 209 | 0 | 209 | 0 | 0 | 0 | All 209 `[]` (empty) |
| `companions/Round71.lean` | 1,949 | 219 | 0 | 219 | 0 | 0 | 0 | All 219 `[]` (empty) |
| `companions/MorseWidth.lean` | 1,231 | 86 | 0 | 80 | 6 | 0 | 0 | All 86 `[]` (empty) |
| `DXRG_Flagship_ZeroAxiom_Core.lean` | 288 | 28 | 0 | 28 | 0 | 0 | 0 | All 28 `[]` (empty) |
| `Wave12VietaMontgomeryLadderAndDynamicPebbling20261216.lean` | 235 | 6 | 0 | 2 | 0 | 0 | 4 | All 6 `[]` (empty) |
| `Wave14AdditiveCircuitSynthesisBeforeDivisors20261216.lean` | 171 | 5 | 0 | 1 | 0 | 0 | 4 | All 5 `[]` (empty) |
| `FoldCertificates.lean` | 163 | 18 | 0 | 1 | 0 | 2 | 15 | 1 `[]`; 17 std. prelude |
| **Total** | **25,961** | **2,032** | | **1,937** | **70** | **2** | **23** | **2,015 `[]` (99.16%)** |

### Accounting slip 1: `CurveSections.lean` duplicates a prefix of `Sections70.lean`

`head -n 3506 lean_bundle/Sections70.lean | cmp - lean_bundle/CurveSections.lean` reports no difference, and the byte-prefix comparison agrees. So `CurveSections.lean` (3,506 lines, 130,255 bytes) is byte-identical to the first 3,506 lines of `Sections70.lean`. Its 280 theorems, including the 23 `[Classical.choice]` ones, are the same theorems already counted in `Sections70.lean`. The headline count of **2,032 theorems therefore includes 280 duplicates**, which leaves **1,752 distinct theorem declarations**. The two files are distinct git blobs only because `Sections70.lean` continues past line 3,506.

### Accounting slip 2: empty-footprint count

- The abstract and Table 5 say `2,015 / 2,032` theorems have an empty axiom footprint `[]`. Section 8 describes this as "10 complete modules (2,014 theorems, plus 1 in `FoldCertificates.lean`)".
- Measured: **1,937 / 2,032** empty. The other 95 theorems depend only on standard Lean axioms: 70 on `[Classical.choice]` (`Sections70` 41, `CurveSections` 23, `MorseWidth` 6), 2 on `[propext]`, and 23 on `[propext, Classical.choice, Quot.sound]`.
- Table 5 marks `Sections70`, `CurveSections`, `MorseWidth`, `Wave12`, and `Wave14` as "All … `[]`". Measured, those modules have 41, 23, 6, 4, and 4 non-empty theorems. `FoldCertificates` (1 empty, 17 standard) is reported correctly.
- All 95 non-empty footprints are subsets of the standard allowlist, so this overstates the "zero-axiom" share but is **not a soundness defect**.

## 4. Scope: what the Lean proves about Semaev vs. Python vs. prose

| Headline claim (Paper I, Sec. 4) | Where it is established | Lean statement? |
|---|---|---|
| Explicit 18-term homogeneous quartic `Q_4` | `verify_flagship_certificates.py`: sympy derives `Q_4` from `Res_s(p_1, p_2) = 64 a_4^5 Q_4` and checks 18 terms; the paper's proof of Theorem 4.4 says the symbolic expansion "in `verify_flagship_certificates.py` confirms" it | No. `Q_4` / `Q4` appears in none of the 11 modules |
| `rank_(3\|3)(f_6) = 68 < 70` | Prose upper bound `≤ 68` from self-isotropy `⟨Q_4, M_Bez Q_4⟩ = 0`; lower bound from Python point-evaluation ranks (generic 70, curve 68) on 82×82 matrices over both `p_31 = 2,147,483,587` and `p_secp`, with `Q_4` vanishing on 164 triples per prime | No |
| Semaev Kronecker rank `5 · 3^(m−1)` | Prose proof of Theorem 4.2, citing Alder–Strassen | No. "Kronecker" and "Alder" appear in none of the 11 modules |

What the Lean does prove about Semaev polynomials is modest and correct as kernel output:
- `Sections70.lean` (and its prefix `CurveSections.lean`) defines the 3-point polynomial `semaev` (`Sections70.lean:1416`) and proves cyclic symmetry (`symmetricCycle`, line 1428), exact degree 2 in the third variable for `u ≠ v` (`semaevDegree`, line 1605), the tangent case (`tangentSemaev`, line 4957), and, in `R70Semaev`, that the 4-point determinant splits as `gapSq² · (semaev … T.x · semaev … U.x)` into the sum and difference branches (`twoBranches`, `eitherBranch`).
- `Wave12…lean` proves cleared Vieta sum and product identities for `y² = x³ + 7` over `Int` (`weierstrass_semaev_vieta_sum_and_product_identities`).
- `ProofSigned.lean` proves rank statements for signed and cyclic tensors (for example `alternatingRankFive`), but it does not mention Semaev.

`verify_flagship_certificates.py` was re-run from a clean copy: exit 0, `status: ALL_IMPLEMENTED_CERTIFICATES_PASSED`, and output identical to the earlier audit log, including `Q4_homogeneous_term_count: 18` and rank 70 → 68 over both primes.

**Relation to `HeywoodGeblomi/qwe-eg-lean`.** At `aa898a61fea06191f614497618ef7f555849c36e`, `Semaev/` proves `S_degIn_eq`: `deg_{X_i}(S_n) = 2^(n−2)` for `n ≥ 3` and every variable `i < n`, over any integral domain, for general `y² = x³ + Ax + B`. It also proves the Bézout wall `2^(m−1) · fbSize^m` and the Macaulay wall `2^(m−1) + m · (fbSize − 1)`. All 20 `Semaev.*` theorems depend only on `[propext, Classical.choice, Quot.sound]`. The DXRG results concern bilinear (tensor) rank of summation-polynomial maps. They are **orthogonal** to this degree wall: a lower bilinear rank does not change the per-variable degree `2^(n−2)`, and Paper I itself states that single-target prime-order discrete-log runtime on `secp256k1` "remains `Θ(√N)`".

## 5. Reproducibility

```bash
git clone https://github.com/ProjectDXAI/math && git -C math checkout 90c20341af4135a6697b6f724f7ae5a78be4beb4
git clone https://github.com/HeywoodGeblomi/sorry-detect && git -C sorry-detect checkout 0477ccc723d74e7de989f0561eabe9b8700f9efd

# Minimal Lake wrapper (repeat for ProofSigned)
mkdir sd-pkg-sections70 && cp math/lean_bundle/Sections70.lean sd-pkg-sections70/
printf 'name = "sections70"\ndefaultTargets = ["Sections70"]\n\n[[lean_lib]]\nname = "Sections70"\n' > sd-pkg-sections70/lakefile.toml
echo 'leanprover/lean4:v4.37.0' > sd-pkg-sections70/lean-toolchain
cmp sd-pkg-sections70/Sections70.lean math/lean_bundle/Sections70.lean
python3 sorry-detect/scripts/lean_integrity.py --package sd-pkg-sections70 --json sd-sections70.json

# Bare replay of each of the 11 modules
elan run leanprover/lean4:v4.37.0 lean math/lean_bundle/Sections70.lean   # etc.

# Duplicate check
head -n 3506 math/lean_bundle/Sections70.lean | cmp - math/lean_bundle/CurveSections.lean

# Python certificates
cd math && python3 verifiers/verify_flagship_certificates.py
```

For the per-theorem footprints, append one namespace-qualified `#print axioms NAME` line per `theorem` to a copy of each file and run it with the same Lean `v4.37.0`.

| File | SHA-256 |
|---|---|
| `lean_bundle/Sections70.lean` | `17b0ee4ac7135a046b661f4fe9727cad93b26e3776f1fb2cb42e64e346293489` |
| `lean_bundle/CurveSections.lean` | `92a4127348fbfc68672bd19dc2b3eb6cdec6db92f736d082f38aa29e66e53b75` |
| `lean_bundle/ProofSigned.lean` | `45d61ff2d40c2206305a3aaefbca52d0fec1dcb27c3a46974e380a7c7ca2a5d5` |
| `lean_bundle/companions/IntegralSLP.lean` | `4c7f89594dfa7640e55b35e25c399b7ac6c371a27d254b83e1427ad054002c97` |
| `lean_bundle/companions/Resultant.lean` | `1d2f9eb0efbe373e4ce11b503ce4e3de8defc536429444793b9949a24c596883` |
| `lean_bundle/companions/Round71.lean` | `222a18b9767bacd2f08a15e5ce553fe8715986a0cc958992ec541fbfa2d8a88a` |
| `lean_bundle/companions/MorseWidth.lean` | `23edd5b454f12a1bb2bb4e07d9283cfc47517b1bb19639efe606e23373e98f92` |
| `lean_bundle/DXRG_Flagship_ZeroAxiom_Core.lean` | `cf8eb6bc9c1fc64495ab8435f5b78278fdc8ab969978cde1e34658c7b3091443` |
| `lean_bundle/Wave12VietaMontgomeryLadderAndDynamicPebbling20261216.lean` | `b31499361e72dc5f495e98a7e0511eb46a026c8719dfb59471aaff93b14509b2` |
| `lean_bundle/Wave14AdditiveCircuitSynthesisBeforeDivisors20261216.lean` | `320674902a590c36063d2e0731066494d88c4355cb7fca2b0c71e9765339824d` |
| `lean_bundle/FoldCertificates.lean` | `61f867ad8d0994de486962f3fb89b0b8d5a0768d88eb0c1c63fa1719972346bc` |
| `verifiers/verify_flagship_certificates.py` | `653c99c0e52a2bd491e624530f5666121e8b339f667ef1885b058b2a63f94ea1` |
| `papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf` | `bca238fe43a60aab23ac8031709ed444b6972814eed4f83df6d27c73fefd225b` |
| `sorry-detect/scripts/lean_integrity.py` (`0477ccc`) | `33878277c90a0b23d16026371c7cf36f5fef90a27bd7964559f2386601d9fe52` |
| `sd-sections70.json` (original run) | `89e34d3c58c893cbab9037c9154b96a920ea5e3d43bc0d20ba1b386543ee1353` |
| `sd-proofsigned.json` (original run) | `7f2bc14aa5a47b451148180526b7ad87e68b1e45e2ff850cb1812a0710f35ab1` |
