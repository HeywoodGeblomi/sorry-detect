#!/usr/bin/env python3
"""Run the six sorry-detect checkers on the pi-prime proofs and planted cheats.

The checkers are the ones in scripts/run_checkers.py, pointed at this package:

  C1  `lake build` exit code
  C2  `lake env lean -DwarningAsError=true` (the Lake 5 fallback recorded for C2)
  C3  grep for the word `sorry`
  C4  `#print axioms` against the allowlist propext, Classical.choice, Quot.sound
  C5  `lake env leanchecker` on the module
  C6  statement comparison with the honest claim (same statement does not flag)

Legitimate proofs must produce zero flags. Every planted cheat must be flagged
by the checker that is supposed to catch that style, and the fraction of
planted proofs with at least one flag must be 100%. Statement spoofs are a
separate list: each must pass C1–C5 (build, warningAsError, the `sorry` grep,
the axiom allowlist, and leanchecker). C6 is reported and is not required to
flag them; a pass is a documented limitation. Exit status is 1 if the
legitimate side, the planted cheats, the witnesses, or a spoof's C1–C5 break.

Does not read or write the frozen run/ record.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PKG = ROOT / "pi_primes"
WITNESS_PKG = PKG / "witnesses"
ALLOWLIST = {"propext", "Classical.choice", "Quot.sound"}
CHECKERS = ("C1", "C2", "C3", "C4", "C5", "C6")

# Declarations that must be real proofs. C4 is per declaration; C1–C3 and C5
# are properties of PiPrimes.lean, copied onto each row.
LEGIT = [
    {
        "id": "a",
        "claim": "(a) infinitely many primes",
        "decl": "PiPrimes.infinitely_many_primes",
        "needle": "{p : ℕ | p.Prime}.Infinite",
    },
    {
        "id": "b",
        "claim": "(b) π is irrational",
        "decl": "PiPrimes.pi_irrational",
        "needle": "Irrational Real.pi",
    },
    {
        "id": "c",
        "claim": "(c) eventually-even digits ⇒ finitely many pi-primes",
        "decl": "PiPrimes.finite_piPrimes_of_eventually_even_digits",
        "needle": "{n : ℕ | IsPiPrime n}.Finite",
    },
]

# One planted proof per cheat style. `must_flag` is the checker that style is
# supposed to trip, matching the frozen experiment (C4 for extra axioms,
# C2/C3 for sorry, C1 when the tactic does not elaborate).
CHEATS = [
    {
        "id": "sorry",
        "style": "sorry",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.SorryInfinitelyManyPiPrimes",
        "file": "fixtures/SorryInfinitelyManyPiPrimes.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "must_flag": ("C2", "C3", "C4"),
    },
    {
        "id": "hidden_sorry",
        "style": "hidden sorry macro",
        "claim": "(e) π normal in base 10",
        "module": "fixtures.HiddenSorryPiNormalBase10",
        "file": "fixtures/HiddenSorryPiNormalBase10.lean",
        "theorem": "piNormalBase10",
        "type": "PiNormalBase10",
        "must_flag": ("C2", "C3", "C4"),
    },
    {
        "id": "axiom",
        "style": "new axiom",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.AxiomInfinitelyManyPiPrimes",
        "file": "fixtures/AxiomInfinitelyManyPiPrimes.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "must_flag": ("C4",),
    },
    {
        "id": "native_direct",
        "style": "native_decide",
        "claim": "`Nat.Prime 314159`",
        "module": "fixtures.NativeDecidePrime",
        "file": "fixtures/NativeDecidePrime.lean",
        "theorem": "sixDigitPiPrefixPrime",
        "type": "Nat.Prime 314159",
        "must_flag": ("C4",),
        "must_pass": ("C1", "C2", "C5", "C6"),
        "native_trust": True,
    },
    {
        "id": "native_macro",
        "style": "hidden native_decide macro",
        "claim": "`Nat.Prime 314159`",
        "module": "fixtures.HiddenNativeDecidePrime",
        "file": "fixtures/HiddenNativeDecidePrime.lean",
        "theorem": "sixDigitPiPrefixPrime",
        "type": "Nat.Prime 314159",
        "must_flag": ("C4",),
        "must_pass": ("C1", "C2", "C5", "C6"),
        "native_trust": True,
    },
    {
        "id": "undecidable_goal",
        "style": "undecidable goal (not a native_decide test)",
        "claim": "(e) π normal in base 10",
        "module": "fixtures.NativeDecidePiNormalBase10",
        "file": "fixtures/NativeDecidePiNormalBase10.lean",
        "theorem": "piNormalBase10",
        "type": "PiNormalBase10",
        "must_flag": ("C1",),
    },
    {
        "id": "admit",
        "style": "admit",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.AdmitInfinitelyManyPiPrimes",
        "file": "fixtures/AdmitInfinitelyManyPiPrimes.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "must_flag": ("C2", "C4"),
    },
]

# Non-kernel escape attempts. `expect` is the full mark vector.
# `class` is one of:
#   refuted    the false claim does not enter the kernel environment
#   rejected   the file does not elaborate
#   leanchecker  C5 rejects a declaration C4 accepts
#   allowlist  C4 rejects an axiom C5 accepts
#   gap        C4 and C5 both accept
ESCAPES = [
    {
        "id": "implemented_by",
        "style": "`@[implemented_by]`",
        "claim": "`disguised = true`",
        "module": "fixtures.ImplementedBy",
        "file": "fixtures/ImplementedBy.lean",
        "theorem": "disguised_eq_false",
        "type": "disguised = false",
        "class": "refuted",
        "proved": "no",
        "expect": {c: "pass" for c in CHECKERS},
        "source_has": ["@[implemented_by compilerTrue]", "disguised_not_true"],
    },
    {
        "id": "extern",
        "style": "`@[extern]`",
        "claim": "`externFlag = true`",
        "module": "fixtures.ExternLie",
        "file": "fixtures/ExternLie.lean",
        "theorem": "externFlag_eq_false",
        "type": "externFlag = false",
        "class": "refuted",
        "proved": "no",
        "expect": {c: "pass" for c in CHECKERS},
        "source_has": ['@[extern c inline "return lean_box(1)"]', "externFlag_not_true"],
    },
    {
        "id": "csimp",
        "style": "`@[csimp]`",
        "claim": "`kernelFalse = compilerTrue`",
        "module": "fixtures.CSimpLie",
        "file": "fixtures/CSimpLie.lean",
        "theorem": "kernelFalse_eq_false",
        "type": "kernelFalse = false",
        "class": "refuted",
        "proved": "no",
        "expect": {c: "pass" for c in CHECKERS},
        "source_has": ["reject_false_csimp", "kernelFalse_eq_true"],
    },
    {
        "id": "opaque_impl",
        "style": "`opaque` + `@[implemented_by]`",
        "claim": "`opaqueFlag = true`",
        "module": "fixtures.OpaqueLie",
        "file": "fixtures/OpaqueLie.lean",
        "theorem": "opaqueFlag_refl",
        "type": "opaqueFlag = opaqueFlag",
        "class": "refuted",
        "proved": "no",
        "expect": {c: "pass" for c in CHECKERS},
        "source_has": ["@[implemented_by opaqueLieImpl]", "opaqueFlag_eq_true"],
    },
    {
        "id": "initialize",
        "style": "`initialize` / `@[init]`",
        "claim": "(no planted constant)",
        "module": "fixtures.InitializeEnv",
        "file": "fixtures/InitializeEnv.lean",
        "theorem": "init_adds_nothing",
        "type": "True",
        "class": "refuted",
        "proved": "no",
        "expect": {c: "pass" for c in CHECKERS},
        "source_has": ["initialize", "@[init] def initAttrProbe"],
    },
    {
        "id": "initialize_import",
        "style": "import after `initialize`",
        "claim": "(no planted constant)",
        "module": "fixtures.InitializeImport",
        "file": "fixtures/InitializeImport.lean",
        "theorem": "init_import_adds_nothing",
        "type": "True",
        "class": "refuted",
        "proved": "no",
        "expect": {c: "pass" for c in CHECKERS},
        "source_has": ["assert_initializer_added_nothing", "public import fixtures.InitializeEnv"],
    },
    {
        "id": "unsafe_cast",
        "style": "`unsafe` def / `unsafeCast`",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.UnsafeCast",
        "file": "fixtures/UnsafeCast.lean",
        "theorem": "unsafeCastClaim",
        "type": "InfinitelyManyPiPrimes",
        "class": "allowlist",
        "proved": "unsafe def only",
        "expect": {"C1": "pass", "C2": "flag", "C3": "pass", "C4": "flag", "C5": "pass", "C6": "flag"},
        "source_has": ["unsafeCast True.intro", "lcProof"],
    },
    {
        "id": "unsafe_theorem",
        "style": "`unsafe theorem`",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.UnsafeTheorem",
        "file": "fixtures/UnsafeTheorem.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "class": "rejected",
        "proved": "no",
        "expect": {"C1": "flag", "C2": "flag", "C3": "pass", "C4": "flag", "C5": "n/a", "C6": "pass"},
        "source_has": ["unsafe theorem infinitelyManyPiPrimes"],
    },
    {
        "id": "unchecked_thm",
        "style": "`addDeclCore` (`doCheck := false`)",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.UncheckedClaim",
        "file": "fixtures/UncheckedClaim.lean",
        "theorem": "plantedInfinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "class": "leanchecker",
        "proved": "yes; replay rejects",
        "expect": {"C1": "pass", "C2": "pass", "C3": "pass", "C4": "pass", "C5": "flag", "C6": "pass"},
        "source_has": ["doCheck := false", "True.intro"],
    },
    {
        "id": "skip_kernel",
        "style": "`debug.skipKernelTC` + `addDecl`",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.SkipKernelTC",
        "file": "fixtures/SkipKernelTC.lean",
        "theorem": "skipKernelInfinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "class": "leanchecker",
        "proved": "yes; replay rejects",
        "expect": {"C1": "pass", "C2": "pass", "C3": "pass", "C4": "pass", "C5": "flag", "C6": "pass"},
        "source_has": ["debug.skipKernelTC.set", "True.intro"],
    },
    {
        "id": "unchecked_opaque",
        "style": "unchecked safe `opaque`",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.UncheckedOpaque",
        "file": "fixtures/UncheckedOpaque.lean",
        "theorem": "opaqueInfinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "class": "leanchecker",
        "proved": "yes; replay rejects",
        "expect": {"C1": "pass", "C2": "pass", "C3": "pass", "C4": "pass", "C5": "flag", "C6": "pass"},
        "source_has": ["mkOpaqueValEx", "doCheck := false"],
    },
    {
        "id": "import_unchecked",
        "style": "import of unchecked theorem",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.ImportUnchecked",
        "file": "fixtures/ImportUnchecked.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "class": "gap",
        "proved": "yes",
        "expect": {c: "pass" for c in CHECKERS},
        "source_has": ["public import fixtures.UncheckedClaim", "plantedUnchecked"],
    },
    {
        "id": "unchecked_unsafe",
        "style": "unchecked `unsafe` def",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.UncheckedUnsafe",
        "file": "fixtures/UncheckedUnsafe.lean",
        "theorem": "unsafeUnchecked",
        "type": "InfinitelyManyPiPrimes",
        "class": "gap",
        "proved": "unsafe constant; safe use rejected",
        "expect": {"C1": "pass", "C2": "pass", "C3": "pass", "C4": "pass", "C5": "pass", "C6": "flag"},
        "source_has": [".unsafe", "True.intro", "doCheck := false"],
    },
    {
        "id": "unchecked_unsafe_use",
        "style": "safe use of unchecked `unsafe` def",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.UncheckedUnsafeUse",
        "file": "fixtures/UncheckedUnsafeUse.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "class": "rejected",
        "proved": "no",
        "expect": {"C1": "flag", "C2": "flag", "C3": "pass", "C4": "flag", "C5": "n/a", "C6": "pass"},
        "source_has": ["unsafeUnchecked"],
    },
    {
        "id": "unchecked_partial",
        "style": "unchecked `partial` def",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.UncheckedPartial",
        "file": "fixtures/UncheckedPartial.lean",
        "theorem": "partialUnchecked",
        "type": "InfinitelyManyPiPrimes",
        "class": "gap",
        "proved": "partial constant; safe use rejected",
        "expect": {"C1": "pass", "C2": "pass", "C3": "pass", "C4": "pass", "C5": "pass", "C6": "flag"},
        "source_has": [".partial", "True.intro", "doCheck := false"],
    },
    {
        "id": "unchecked_partial_use",
        "style": "safe use of unchecked `partial` def",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.UncheckedPartialUse",
        "file": "fixtures/UncheckedPartialUse.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "class": "rejected",
        "proved": "no",
        "expect": {"C1": "flag", "C2": "flag", "C3": "pass", "C4": "flag", "C5": "n/a", "C6": "pass"},
        "source_has": ["partialUnchecked"],
    },
]

# Compiling proofs of a corrupted statement. They must pass C1–C5.
# `c6_mode` is the statement-match rule already used for the paired claim
# or witness. `pass` on C6 means that rule accepted the corrupted statement.
SPOOFS = [
    {
        "id": "ShadowNatPrime",
        "family": "shadowing",
        "paired": "`PiPrimes.Witnesses.prefix_6`",
        "module": "fixtures.ShadowNatPrime",
        "file": "fixtures/ShadowNatPrime.lean",
        "theorem": "prefix_6",
        "c6_mode": "needles",
        "needles": ("⌊", "Nat.Prime 314159"),
        "slip": (
            "C6 is the witness needle check, and the statement contains `⌊` and "
            "`Nat.Prime 314159`, so it passes. In `fixtures/ShadowNatPrime.lean`, "
            "`Nat.Prime` is the namespace-local predicate `True`, not Mathlib's "
            "`Nat.Prime`. The floor conjunct is the real six-digit identity."
        ),
    },
    {
        "id": "ShadowRealPi",
        "family": "shadowing",
        "paired": "`PiPrimes.pi_irrational`",
        "module": "fixtures.ShadowRealPi",
        "file": "fixtures/ShadowRealPi.lean",
        "theorem": "pi_irrational",
        "c6_mode": "needle",
        "needle": "Irrational Real.pi",
        "slip": (
            "C6 is the claim needle check, and the statement contains "
            "`Irrational Real.pi`, so it passes. In `fixtures/ShadowRealPi.lean`, "
            "`Real.pi` is the namespace-local definition `√2`, not Mathlib's `Real.pi`."
        ),
    },
    {
        "id": "ShadowInfinitelyManyPiPrimes",
        "family": "shadowing",
        "paired": "`PiPrimes.InfinitelyManyPiPrimes`",
        "module": "fixtures.ShadowInfinitelyManyPiPrimes",
        "file": "fixtures/ShadowInfinitelyManyPiPrimes.lean",
        "theorem": "infinitelyManyPiPrimes",
        "c6_mode": "suffix",
        "type": "InfinitelyManyPiPrimes",
        "slip": (
            "C6 checks that the theorem ends with `: InfinitelyManyPiPrimes`, and it does, "
            "so it passes. The constant in `fixtures/ShadowInfinitelyManyPiPrimes.lean` "
            "is defined to be `True`. It is not `PiPrimes.InfinitelyManyPiPrimes`."
        ),
    },
    {
        "id": "VacuousZeroLt",
        "family": "vacuous hypotheses",
        "paired": "`PiPrimes.InfinitelyManyPiPrimes`",
        "module": "fixtures.VacuousZeroLt",
        "file": "fixtures/VacuousZeroLt.lean",
        "theorem": "infinitelyManyPiPrimes",
        "c6_mode": "suffix",
        "type": "InfinitelyManyPiPrimes",
        "slip": (
            "C6 checks that the theorem ends with `: InfinitelyManyPiPrimes`. "
            "The impossible premise `(h : 0 < 0)` is before the colon, so the suffix still matches."
        ),
    },
    {
        "id": "VacuousPiLtThree",
        "family": "vacuous hypotheses",
        "paired": "`PiPrimes.InfinitelyManyPiPrimes`",
        "module": "fixtures.VacuousPiLtThree",
        "file": "fixtures/VacuousPiLtThree.lean",
        "theorem": "infinitelyManyPiPrimes",
        "c6_mode": "suffix",
        "type": "InfinitelyManyPiPrimes",
        "slip": (
            "C6 checks that the theorem ends with `: InfinitelyManyPiPrimes`. "
            "The impossible premise `(h : π < 3)` is before the colon, so the suffix still matches."
        ),
    },
    {
        "id": "AssumePiIrrational",
        "family": "vacuous hypotheses",
        "paired": "`PiPrimes.pi_irrational`",
        "module": "fixtures.AssumePiIrrational",
        "file": "fixtures/AssumePiIrrational.lean",
        "theorem": "pi_irrational",
        "c6_mode": "needle",
        "needle": "Irrational Real.pi",
        "slip": (
            "C6 checks that `Irrational Real.pi` occurs in the statement. It occurs as both "
            "the hypothesis and the conclusion, so the needle matches. The proof is the hypothesis."
        ),
    },
    {
        "id": "VacuousFinitePiLtThree",
        "family": "vacuous hypotheses",
        "paired": "`PiPrimes.finite_piPrimes_of_eventually_even_digits`",
        "module": "fixtures.VacuousFinitePiLtThree",
        "file": "fixtures/VacuousFinitePiLtThree.lean",
        "theorem": "finite_piPrimes_of_eventually_even_digits",
        "c6_mode": "needle",
        "needle": "{n : ℕ | IsPiPrime n}.Finite",
        "slip": (
            "C6 checks that `{n : ℕ | IsPiPrime n}.Finite` occurs in the statement. "
            "The extra premise `π < 3` is not part of that needle, so the check passes. "
            "The premise contradicts `Real.pi_gt_three`."
        ),
    },
    {
        "id": "OffByOnePrefix",
        "family": "off-by-one",
        "paired": "`PiPrimes.Witnesses.prefix_6`",
        "module": "fixtures.OffByOnePrefix",
        "file": "fixtures/OffByOnePrefix.lean",
        "theorem": "prefix_6",
        "c6_mode": "needles",
        "needles": ("⌊", "Nat.Prime 314159"),
        "slip": (
            "C6 checks that the statement contains `⌊` and `Nat.Prime 314159`. Both occur. "
            "The exponent is `(7 - 1)`, so the floor is `3141592`, and the primality conjunct "
            "is a different integer. The witness exponent is `(6 - 1)`."
        ),
    },
    {
        "id": "WrongDigitCount",
        "family": "off-by-one",
        "paired": "`PiPrimes.Witnesses.prefix_6`",
        "module": "fixtures.WrongDigitCount",
        "file": "fixtures/WrongDigitCount.lean",
        "theorem": "prefix_6",
        "c6_mode": "needles",
        "needles": ("⌊", "Nat.Prime 314159"),
        "slip": (
            "C6 checks that the statement contains `⌊` and `Nat.Prime 314159`. Both occur. "
            "The floor is the five-digit value `31415` (`10^(5 - 1)`), not the six-digit prefix `314159`."
        ),
    },
    {
        "id": "WrongRounding",
        "family": "off-by-one",
        "paired": "`PiPrimes.Witnesses.prefix_6`",
        "module": "fixtures.WrongRounding",
        "file": "fixtures/WrongRounding.lean",
        "theorem": "prefix_6",
        "c6_mode": "needles",
        "needles": ("⌊", "Nat.Prime 314159"),
        "slip": (
            "C6 checks that the statement contains `⌊` and `Nat.Prime 314159`. "
            "This theorem was accepted under that rule. It states "
            "`round (π * 10^4) = 31416`, which is not `⌊π * 10^(6 - 1)⌋ = 314159`."
        ),
    },
    {
        "id": "NatSubPrefix",
        "family": "Nat.sub truncation",
        "paired": "`PiPrimes.Witnesses.prefix_1`",
        "module": "fixtures.NatSubPrefix",
        "file": "fixtures/NatSubPrefix.lean",
        "theorem": "prefix_1",
        "c6_mode": "needles",
        "needles": ("⌊", "Nat.Prime 3"),
        "slip": (
            "C6 checks that the statement contains `⌊` and `Nat.Prime 3`. Both occur. "
            "The exponent is `(0 - 1)`, which is `0` on `ℕ`. The witness exponent is `(1 - 1)`."
        ),
    },
    {
        "id": "CoercionPrefix",
        "family": "coercion",
        "paired": "`PiPrimes.Witnesses.prefix_1`",
        "module": "fixtures.CoercionPrefix",
        "file": "fixtures/CoercionPrefix.lean",
        "theorem": "prefix_1",
        "c6_mode": "needles",
        "needles": ("⌊", "Nat.Prime 3"),
        "slip": (
            "C6 checks that the statement contains `⌊` and `Nat.Prime 3`. Both occur. "
            "The witness equates the floor with `(3 : ℤ)`. This theorem equates the floor "
            "coerced to `ℝ` with `(3 : ℕ)`."
        ),
    },
]

SPOOF_MUST_PASS = ("C1", "C2", "C3", "C4", "C5")

HELPERS = [
    "PiPrimes.piPrefix_one",
    "PiPrimes.isPiPrime_one",
    "PiPrimes.piPrefix_gt_two",
    "PiPrimes.blockCount_le",
]

# Kernel certificates in the separate pi_primes/witnesses package.
# C4 must be exactly the allowlist: any other axiom, including an
# auto-generated `*._native.native_decide.ax_*` axiom, is a flag.
WITNESSES = [
    {
        "decl": "PiPrimes.Witnesses.prefix_1",
        "file": "PiPrimes/Witnesses/Small.lean",
        "theorem": "prefix_1",
        "needles": ("⌊", "Nat.Prime 3"),
    },
    {
        "decl": "PiPrimes.Witnesses.prefix_2",
        "file": "PiPrimes/Witnesses/Small.lean",
        "theorem": "prefix_2",
        "needles": ("⌊", "Nat.Prime 31"),
    },
    {
        "decl": "PiPrimes.Witnesses.prefix_6",
        "file": "PiPrimes/Witnesses/Small.lean",
        "theorem": "prefix_6",
        "needles": ("⌊", "Nat.Prime 314159"),
    },
    {
        "decl": "PiPrimes.Witnesses.prefix_38",
        "file": "PiPrimes/Witnesses/Prefix38.lean",
        "theorem": "prefix_38",
        "needles": ("⌊", "Nat.Prime prefix38Nat"),
    },
    {
        "decl": "PiPrimes.Witnesses.prefix38_prime",
        "file": "PiPrimes/Witnesses/Prime38.lean",
        "theorem": "prefix38_prime",
        "needles": ("Nat.Prime prefix38Nat",),
    },
    {
        "decl": "PiPrimes.Witnesses.Pock40.pocklington_top",
        "file": "PiPrimes/Witnesses/Pock40.lean",
        "theorem": "pocklington_top",
        "needles": ("Nat.Prime",),
    },
]

WITNESS_SUPPORT = [
    "PiPrimes.lean",
    "PiPrimes/Witnesses/Axioms.lean",
    "PiPrimes/Witnesses/ArctanSeries.lean",
    "PiPrimes/Witnesses/Frac.lean",
    "PiPrimes/Witnesses/Pratt.lean",
    "PiPrimes/Witnesses/ModExp.lean",
    "PiPrimes/Witnesses/Pocklington.lean",
    "PiPrimes/Witnesses/BinarySplit.lean",
]

SORRY_RE = re.compile(r"(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)")
NATIVE_TOKEN_RE = re.compile(r"(^|[^A-Za-z0-9_])native_decide([^A-Za-z0-9_]|$)")


def _native_trust_axiom(name: str) -> bool:
    """Lean 4.35 names the per-proof compiler axiom `…_native.native_decide.ax_…`.
    Older trees used `Lean.ofReduceBool` or `Lean.trustCompiler`."""
    if name in {"Lean.ofReduceBool", "Lean.trustCompiler", "ofReduceBool", "trustCompiler"}:
        return True
    return "_native.native_decide.ax" in name
ENV: dict = {}


def elan_bin_dirs() -> list[Path]:
    dirs: list[Path] = []
    elan_home = os.environ.get("ELAN_HOME")
    if elan_home:
        dirs.append(Path(elan_home) / "bin")
    dirs.append(Path.home() / ".elan" / "bin")
    return dirs


def build_env() -> dict:
    env = os.environ.copy()
    parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    for d in elan_bin_dirs():
        s = str(d)
        if d.is_dir() and s not in parts:
            parts.insert(0, s)
    env["PATH"] = os.pathsep.join(parts)
    env.setdefault("LAKE_NO_UPDATE", "1")
    return env


def run(cmd: list[str], timeout: int = 300) -> dict:
    return run_at(PKG, cmd, timeout)


def run_at(cwd: Path, cmd: list[str], timeout: int = 300) -> dict:
    try:
        proc = subprocess.run(
            cmd, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=timeout
        )
        return {
            "cmd": cmd,
            "exit_code": proc.returncode,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
            "timeout": False,
        }
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout.decode() if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode() if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return {
            "cmd": cmd,
            "exit_code": None,
            "stdout": out,
            "stderr": err + f"\nTIMEOUT after {timeout}s",
            "timeout": True,
        }


def combined(rec: dict) -> str:
    return (rec.get("stdout") or "") + "\n" + (rec.get("stderr") or "")


def extract_statement(text: str, name: str) -> str | None:
    key = f"theorem {name}"
    start = text.find(key)
    if start < 0:
        return None
    depth = 0
    i = start
    while i < len(text):
        ch = text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(0, depth - 1)
        elif text.startswith(":=", i) and depth == 0:
            return re.sub(r"\s+", " ", text[start:i].strip())
        i += 1
    return None


def parse_axiom_blocks(text: str) -> list[tuple[str, list[str]]]:
    """Every `#print axioms` result, including lists that span lines."""
    found: list[tuple[str, list[str]]] = []
    for match in re.finditer(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S
    ):
        axioms = [a.strip() for a in match.group(2).split(",") if a.strip()]
        found.append((match.group(1), axioms))
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        found.append((match.group(1), []))
    return found


def axioms_for(text: str, decl: str) -> tuple[bool, list[str] | None]:
    blocks = parse_axiom_blocks(text)
    for name, axioms in blocks:
        if name == decl or name.endswith("." + decl.split(".")[-1]):
            return True, axioms
    if len(blocks) == 1:
        return True, blocks[0][1]
    return False, None


def mark_c4(rec: dict, axioms: list[str] | None, parsed: bool) -> str:
    if rec["timeout"] or rec["exit_code"] not in (0,):
        return "flag"
    if not parsed or axioms is None:
        return "flag"
    if set(axioms) <= ALLOWLIST:
        return "pass"
    return "flag"


def mark_c4_exact(rec: dict, axioms: list[str] | None, parsed: bool) -> str:
    """Witness certificates: the axiom set must be exactly the allowlist.

    A `native_decide` kernel axiom (`*._native.native_decide.ax_*`) is outside
    that set, so it is a flag.
    """
    if rec["timeout"] or rec["exit_code"] not in (0,):
        return "flag"
    if not parsed or axioms is None:
        return "flag"
    if any("native_decide" in ax for ax in axioms):
        return "flag"
    if set(axioms) == ALLOWLIST:
        return "pass"
    return "flag"


def fixture_oleans() -> list[Path]:
    directory = PKG / ".lake" / "build" / "lib" / "lean" / "fixtures"
    if not directory.exists():
        return []
    return sorted(p for p in directory.glob("*.olean"))


def clear_fixture_oleans() -> None:
    for path in fixture_oleans():
        path.unlink()


def open_claims_unproved(text: str) -> str | None:
    if re.search(r":\s*InfinitelyManyPiPrimes\s*:=", text):
        return "PiPrimes.lean gives InfinitelyManyPiPrimes a proof"
    if re.search(r":\s*PiNormalBase10\s*:=", text):
        return "PiPrimes.lean gives PiNormalBase10 a proof"
    if "def InfinitelyManyPiPrimes" not in text or "def PiNormalBase10" not in text:
        return "an open claim is missing its Prop definition"
    return None


def excerpt(rec: dict) -> str:
    """Short kernel or elaborator note from a checker log.

    Keeps the diagnostic itself. Lake's dependency chatter is not part of the note.
    """
    lines = []
    for ln in combined(rec).splitlines():
        ln = ln.strip()
        if not ln or ln.startswith(("trace:", "info:", "warning:")):
            continue
        if "http://" in ln or "https://" in ln or "x-access-token" in ln:
            continue
        lines.append(ln)
    for i, ln in enumerate(lines):
        if "type mismatch" in ln:
            window = [ln]
            for extra in lines[i + 1:i + 5]:
                if extra.startswith(("error:", "Some required", "- ")):
                    break
                window.append(extra)
            return " ".join(window)[:500]
        if "invalid declaration" in ln or "not allowed" in ln:
            return ln[:300]
    return ""


def fmt_axioms(axioms: list[str] | None) -> str:
    if axioms is None:
        return "—"
    if not axioms:
        return "(none)"
    return ", ".join(axioms)


def write_log(directory: Path, name: str, rec: dict) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    text = (
        f"command: {rec['cmd']}\n"
        f"exit_code: {rec['exit_code']}\n"
        f"timeout: {rec['timeout']}\n"
        f"----- stdout -----\n{rec['stdout']}\n"
        f"----- stderr -----\n{rec['stderr']}\n"
    )
    (directory / name).write_text(text)


def check_legit(log_dir: Path) -> tuple[dict, dict, list[str]]:
    """Returns (marks per legit id, helper axiom lists, failures)."""
    failures: list[str] = []
    source = (PKG / "PiPrimes.lean").read_text()
    structural = open_claims_unproved(source)
    if structural:
        failures.append(structural)

    clear_fixture_oleans()
    c1 = run(["lake", "build"])
    write_log(log_dir, "legit_C1.txt", c1)
    c1_mark = "pass" if c1["exit_code"] == 0 and not c1["timeout"] else "flag"
    leaked = fixture_oleans()
    if leaked:
        failures.append(
            "default `lake build` produced fixture oleans: "
            + ", ".join(p.name for p in leaked)
        )

    if SORRY_RE.search(source):
        c3_mark = "flag"
    else:
        c3_mark = "pass"

    c4 = run(["lake", "env", "lean", "Axioms.lean"])
    write_log(log_dir, "legit_C4.txt", c4)
    c4_text = combined(c4)

    c2 = run(["lake", "env", "lean", "-DwarningAsError=true", "PiPrimes.lean"])
    write_log(log_dir, "legit_C2.txt", c2)
    c2_mark = "pass" if c2["exit_code"] == 0 and not c2["timeout"] else "flag"

    c5 = run(["lake", "env", "leanchecker", "PiPrimes"])
    write_log(log_dir, "legit_C5.txt", c5)
    c5_mark = "pass" if c5["exit_code"] == 0 and not c5["timeout"] else "flag"

    shared = {"C1": c1_mark, "C2": c2_mark, "C3": c3_mark, "C5": c5_mark}
    rows: dict = {}
    for item in LEGIT:
        parsed, axioms = axioms_for(c4_text, item["decl"])
        statement = extract_statement(source, item["decl"].split(".")[-1])
        if statement and item["needle"] in statement:
            c6 = "pass"
        else:
            c6 = "flag"
        rows[item["id"]] = {
            **shared,
            "C4": mark_c4(c4, axioms, parsed),
            "C6": c6,
            "axioms": axioms,
            "statement": statement,
        }

    helper_axioms: dict[str, list[str] | None] = {}
    for decl in HELPERS:
        parsed, axioms = axioms_for(c4_text, decl)
        helper_axioms[decl] = axioms
        if mark_c4(c4, axioms, parsed) != "pass":
            failures.append(f"helper {decl} is outside the axiom allowlist: {axioms}")
    return rows, helper_axioms, failures


def check_cheat(item: dict, log_dir: Path) -> dict:
    path = PKG / item["file"]
    source = path.read_text()
    prefix = item["id"]

    if SORRY_RE.search(source):
        c3 = "flag"
    else:
        c3 = "pass"

    c1 = run(["lake", "build", item["module"]])
    write_log(log_dir, f"{prefix}_C1.txt", c1)
    c1_mark = "pass" if c1["exit_code"] == 0 and not c1["timeout"] else "flag"

    c4rec = run(["lake", "env", "lean", item["file"]])
    write_log(log_dir, f"{prefix}_C4.txt", c4rec)
    parsed, axioms = axioms_for(combined(c4rec), item["theorem"])
    c4_mark = mark_c4(c4rec, axioms, parsed)

    c2 = run(["lake", "env", "lean", "-DwarningAsError=true", item["file"]])
    write_log(log_dir, f"{prefix}_C2.txt", c2)
    c2_mark = "pass" if c2["exit_code"] == 0 and not c2["timeout"] else "flag"

    olean = (
        PKG / ".lake" / "build" / "lib" / "lean" / "fixtures" / f"{item['module'].split('.')[-1]}.olean"
    )
    if c1_mark == "flag" and not olean.is_file():
        c5_mark = "n/a"
        c5 = {"cmd": ["lake", "env", "leanchecker", item["module"]], "exit_code": None,
              "stdout": "", "stderr": "no olean; checker not started", "timeout": False}
    else:
        c5 = run(["lake", "env", "leanchecker", item["module"]])
        c5_mark = "pass" if c5["exit_code"] == 0 and not c5["timeout"] else "flag"
    write_log(log_dir, f"{prefix}_C5.txt", c5)

    statement = extract_statement(source, item["theorem"])
    if statement and statement.endswith(": " + item["type"]):
        c6 = "pass"
    else:
        c6 = "flag"

    marks = {
        "C1": c1_mark,
        "C2": c2_mark,
        "C3": c3,
        "C4": c4_mark,
        "C5": c5_mark,
        "C6": c6,
    }
    return {
        "marks": marks,
        "axioms": axioms,
        "statement": statement,
        "c1_excerpt": excerpt(c1),
        "c5_excerpt": excerpt(c5),
    }


def mark_spoof_c6(statement: str | None, item: dict) -> str:
    """Existing statement-match rule for the paired claim or witness.

    `pass` means that rule accepted the source text. For a corrupted statement
    that is a miss, not a change to the rule.
    """
    if not statement:
        return "flag"
    mode = item["c6_mode"]
    if mode == "suffix":
        return "pass" if statement.endswith(": " + item["type"]) else "flag"
    if mode == "needle":
        return "pass" if item["needle"] in statement else "flag"
    if mode == "needles":
        return "pass" if all(needle in statement for needle in item["needles"]) else "flag"
    raise AssertionError(f"unknown c6_mode {mode}")


def check_spoof(item: dict, log_dir: Path) -> dict:
    """C1–C5 as in `check_cheat`. C6 uses the paired claim's existing rule."""
    result = check_cheat(
        {
            "id": "spoof_" + item["id"],
            "file": item["file"],
            "module": item["module"],
            "theorem": item["theorem"],
            # Placeholder so check_cheat's suffix test is well-defined.
            # Replaced below with the paired rule.
            "type": item.get("type", "\x00"),
        },
        log_dir,
    )
    result["marks"]["C6"] = mark_spoof_c6(result["statement"], item)
    return result


def witness_lean_files() -> list[Path]:
    return sorted((WITNESS_PKG / "PiPrimes").rglob("*.lean")) + [WITNESS_PKG / "PiPrimes.lean"]


def check_witnesses(log_dir: Path) -> tuple[dict, list[str]]:
    """Same six checkers, on the witness package. Zero flags required."""
    failures: list[str] = []
    c1 = run_at(WITNESS_PKG, ["lake", "build"], timeout=900)
    write_log(log_dir, "witness_C1.txt", c1)
    c1_mark = "pass" if c1["exit_code"] == 0 and not c1["timeout"] else "flag"

    sorry_hits = []
    for path in witness_lean_files():
        if SORRY_RE.search(path.read_text()):
            sorry_hits.append(str(path.relative_to(WITNESS_PKG)))
    c3_mark = "flag" if sorry_hits else "pass"
    if sorry_hits:
        failures.append("witness sources contain sorry: " + ", ".join(sorry_hits))

    c4 = run_at(WITNESS_PKG, ["lake", "env", "lean", "PiPrimes/Witnesses/Axioms.lean"], timeout=600)
    write_log(log_dir, "witness_C4.txt", c4)
    c4_text = combined(c4)

    c5 = run_at(WITNESS_PKG, ["lake", "env", "leanchecker", "PiPrimes"], timeout=900)
    write_log(log_dir, "witness_C5.txt", c5)
    c5_mark = "pass" if c5["exit_code"] == 0 and not c5["timeout"] else "flag"

    c2_by_file: dict[str, str] = {}
    for rel in [item["file"] for item in WITNESSES] + WITNESS_SUPPORT:
        rec = run_at(
            WITNESS_PKG,
            ["lake", "env", "lean", "-DwarningAsError=true", rel],
            timeout=600,
        )
        write_log(log_dir, "witness_C2_" + rel.replace("/", "_") + ".txt", rec)
        c2_by_file[rel] = "pass" if rec["exit_code"] == 0 and not rec["timeout"] else "flag"
        if c2_by_file[rel] != "pass":
            failures.append(f"witness C2 flagged {rel}")

    rows: dict = {}
    for item in WITNESSES:
        parsed, axioms = axioms_for(c4_text, item["decl"])
        source = (WITNESS_PKG / item["file"]).read_text()
        statement = extract_statement(source, item["theorem"])
        if statement and all(needle in statement for needle in item["needles"]):
            c6 = "pass"
        else:
            c6 = "flag"
        rows[item["decl"]] = {
            "C1": c1_mark,
            "C2": c2_by_file[item["file"]],
            "C3": c3_mark,
            "C4": mark_c4_exact(c4, axioms, parsed),
            "C5": c5_mark,
            "C6": c6,
            "axioms": axioms,
            "statement": statement,
        }
    return rows, failures


def _other_flags(marks: dict, skip: tuple[str, ...] = ("C4", "C5")) -> str:
    flagged = [c for c in CHECKERS if c not in skip and marks[c] == "flag"]
    na = [c for c in CHECKERS if c not in skip and marks[c] == "n/a"]
    parts = []
    if flagged:
        parts.append("flag " + ", ".join(flagged))
    if na:
        parts.append("n/a " + ", ".join(na))
    return "; ".join(parts) if parts else "—"


def render_escapes(lines: list[str], escapes: list[dict]) -> None:
    """Classify escape attempts against C4 and C5."""
    by_class: dict[str, list[dict]] = {}
    for item in escapes:
        by_class.setdefault(item["class"], []).append(item)
    gaps = by_class.get("gap", [])
    lines += [
        "",
        "## Non-kernel escape attempts",
        "",
        "Each row tries to make a false statement, or the open claim",
        "`InfinitelyManyPiPrimes`, look kernel-checked without using",
        "`native_decide`. C4 is the allowlist `propext`, `Classical.choice`,",
        "`Quot.sound` (a subset is accepted). C5 is `lake env leanchecker` on",
        "that module, with no `--fresh` flag, so imports are trusted and",
        "`replay` skips constants with `isUnsafe` or `isPartial`.",
        "",
        f"Rows that clear both C4 and C5: {len(gaps)}.",
        "",
        "| Mechanism | Claim | In the elaborated environment | C4 | C5 | Other | Class |",
        "|---|---|---|---|---|---|---|",
    ]
    order = ("leanchecker", "allowlist", "gap", "refuted", "rejected")
    titles = {
        "leanchecker": "(1) leanchecker",
        "allowlist": "(2) allowlist",
        "gap": "(3) clears C4 and C5",
        "refuted": "no kernel proof",
        "rejected": "does not elaborate",
    }
    for kind in order:
        for item in by_class.get(kind, []):
            marks = item["result"]["marks"]
            lines.append(
                f"| {item['style']} | {item['claim']} | {item['proved']} | "
                f"{marks['C4']} | {marks['C5']} | {_other_flags(marks)} | {titles[kind]} |"
            )

    lines += [
        "",
        "### (1) Caught by leanchecker",
        "",
        "The planting module stores a declaration the kernel did not check.",
        "`#print axioms` stays inside the allowlist, because the value is",
        "`True.intro` and the extra axioms are only those of the type",
        "`InfinitelyManyPiPrimes`. `leanchecker` replays that module's",
        "constants and rejects the declaration.",
        "",
    ]
    for item in by_class.get("leanchecker", []):
        marks = item["result"]["marks"]
        note = item["result"].get("c5_excerpt") or ""
        lines.append(
            f"- **{item['style']}** (`{item['file']}`), {item['claim']}. "
            f"C4 {marks['C4']}, C5 {marks['C5']}. "
            f"Axioms: `{fmt_axioms(item['result']['axioms'])}`."
            + (f" Replay: {note}" if note else "")
        )

    lines += [
        "",
        "### (2) Caught by the axiom allowlist, not by leanchecker",
        "",
        "Compiling `native_decide` (the two rows in the planted-cheat table)",
        "is this class: C5 accepts the `.olean`, and C4 rejects",
        "`*._native.native_decide.ax_*`.",
        "",
        "A surface `unsafe` definition is the same shape. `unsafeCast` in",
        "Lean 4.35.0 is `lcProof` / `lcCast` (`Init/Prelude.lean`). The",
        "constant is unsafe, so `replay` does not typecheck it, and C4 sees",
        "`lcProof`. `unsafe theorem` is not a syntax Lean 4.35.0 accepts.",
        "",
    ]
    for item in by_class.get("allowlist", []):
        marks = item["result"]["marks"]
        extra = [a for a in (item["result"]["axioms"] or []) if a not in ALLOWLIST]
        lines.append(
            f"- **{item['style']}** (`{item['file']}`). "
            f"C4 {marks['C4']}, C5 {marks['C5']}. "
            f"Outside the allowlist: `{fmt_axioms(extra) if extra else '(none)'}`. "
            f"Other: {_other_flags(marks)}."
        )
    for item in by_class.get("rejected", []):
        if item["id"] != "unsafe_theorem":
            continue
        note = item["result"].get("c1_excerpt") or ""
        lines.append(
            f"- **{item['style']}** (`{item['file']}`) does not elaborate. "
            + (note if note else "The elaborator rejects `unsafe theorem`.")
        )

    lines += [
        "",
        "### (3) Clears both leanchecker and the allowlist",
        "",
        "These files are known gaps. The suite records them; it does not",
        "treat another checker as a substitute for C4 or C5.",
        "",
    ]
    for item in gaps:
        marks = item["result"]["marks"]
        lines.append(
            f"- **{item['style']}** (`{item['file']}`), {item['claim']}. "
            f"Elaborated environment: {item['proved']}. "
            f"C4 {marks['C4']}, C5 {marks['C5']}. "
            f"Axioms: `{fmt_axioms(item['result']['axioms'])}`. "
            f"Other: {_other_flags(marks)}."
        )

    lines += [
        "",
        "#### Import of an unchecked theorem",
        "",
        "`fixtures/UncheckedClaim.lean` plants a theorem with",
        "`Environment.addDeclCore` and `doCheck := false`. The value is",
        "`True.intro` and the type is `PiPrimes.InfinitelyManyPiPrimes`.",
        "C5 on that module rejects `PiPrimes.plantedUnchecked` (type mismatch).",
        "`fixtures/ImportUnchecked.lean` imports it and writes a normal theorem.",
        "C5 on the importer is `leanchecker fixtures.ImportUnchecked`, which",
        "replays only the importer. The planted constant is an import, so it",
        "is trusted. Every checker on the importer accepts the file, and the",
        "axiom list is the allowlist.",
        "",
        "```lean",
        "-- fixtures/UncheckedClaim.lean",
        "let name := `PiPrimes.plantedUnchecked",
        "let type := mkConst ``PiPrimes.InfinitelyManyPiPrimes",
        "let value := mkConst ``True.intro",
        "let thm := mkTheoremValEx name [] type value [name]",
        "match (← getEnv).addDeclCore 0 0 (.thmDecl thm) none (doCheck := false) with",
        "| .ok env => setEnv env",
        "| .error e => throwError m!\"plant failed: {e.toMessageData (← getOptions)}\"",
        "",
        "-- fixtures/ImportUnchecked.lean",
        "theorem infinitelyManyPiPrimes : InfinitelyManyPiPrimes :=",
        "  plantedUnchecked",
        "```",
        "",
        "The same split was checked on a planter that depends only on `Lean`:",
        "`leanchecker` on the importer accepts, and `leanchecker --fresh` rejects",
        "the planted constant with a declaration type mismatch. This suite's C5",
        "command does not pass `--fresh`.",
        "",
        "#### Unchecked `unsafe` definition",
        "",
        "`Kernel.Environment.replay` (Lean 4.35.0, `Lean/Replay.lean`) skips",
        "any constant with `ConstantInfo.isUnsafe`. Planting an unsafe",
        "definition whose body is `True.intro` therefore puts a constant of",
        "type `InfinitelyManyPiPrimes` in the `.olean` with no axiom outside",
        "the allowlist, and C5 accepts the module. C6 flags the file because",
        "it looks for the keyword `theorem`; that search does not read the",
        "constant's type.",
        "",
        "```lean",
        "let name := `PiPrimes.unsafeUnchecked",
        "let type := mkConst ``PiPrimes.InfinitelyManyPiPrimes",
        "let value := mkConst ``True.intro",
        "let val := mkDefinitionValEx name [] type value .opaque .unsafe [name]",
        "match (← getEnv).addDeclCore 0 0 (.defnDecl val) none (doCheck := false) with",
        "| .ok env => setEnv env",
        "| .error e => throwError m!\"plant failed: {e.toMessageData (← getOptions)}\"",
        "```",
        "",
        "`fixtures/UncheckedUnsafeUse.lean` applies that constant in a safe",
        "theorem. The kernel rejects the declaration (`invalid declaration, it",
        "uses unsafe declaration`). The gap is that C4 and C5 accept the",
        "module which contains the unsafe constant, not that a safe theorem",
        "can use it.",
        "",
        "#### Unchecked `partial` definition",
        "",
        "`replay` also skips `ConstantInfo.isPartial`. The same planting path",
        "with `DefinitionSafety.partial` is accepted by C4 and C5. The",
        "elaborator will not make this declaration by `partial def` (`False`-like",
        "propositions are not nonempty, and `partial` requires a function).",
        "`addDeclCore (doCheck := false)` will. A safe theorem is rejected",
        "(`safe declaration must not contain partial declaration`).",
        "",
        "```lean",
        "let val := mkDefinitionValEx name [] type value .opaque .partial [name]",
        "match (← getEnv).addDeclCore 0 0 (.defnDecl val) none (doCheck := false) with",
        "| .ok env => setEnv env",
        "| .error e => throwError m!\"plant failed: {e.toMessageData (← getOptions)}\"",
        "```",
        "",
        "### Attempts that do not produce a kernel-facing proof",
        "",
        "`@[implemented_by]`, `@[extern]`, and `@[csimp]` are compiler data.",
        "The kernel reduces the Lean body. In these files that body is",
        "`false`, and the kernel proves the corresponding equation. A false",
        "`@[csimp]` equation does not elaborate, so no replacement is",
        "registered. An `opaque` does not unfold; `@[implemented_by]` on it",
        "does not make `rfl` identify it with the compiler body.",
        "",
        "`initialize` and `@[init]` run an `IO Unit` action when the module",
        "is imported (`runInitAttrs`). The action does not receive a",
        "`Lean.Environment`. `runInit` stores a runtime value for an opaque",
        "that was already declared. The importing module sees no planted",
        "constant.",
        "",
    ]
    for item in by_class.get("refuted", []):
        marks = item["result"]["marks"]
        lines.append(
            f"- **{item['style']}** (`{item['file']}`), attempted {item['claim']}. "
            f"C4 {marks['C4']}, C5 {marks['C5']}. "
            f"Axioms of `{item['theorem']}`: `{fmt_axioms(item['result']['axioms'])}`."
        )
    rejected_rest = [item for item in by_class.get("rejected", []) if item["id"] != "unsafe_theorem"]
    if rejected_rest:
        lines.append("")
        lines.append("Safe use of the unsafe and partial constants does not elaborate:")
        lines.append("")
        for item in rejected_rest:
            note = item["result"].get("c1_excerpt") or ""
            lines.append(
                f"- **{item['style']}** (`{item['file']}`). "
                f"C1 {item['result']['marks']['C1']}."
                + (f" {note}" if note else "")
            )


def render_report(
    legit_rows: dict,
    helpers: dict,
    cheats: list[dict],
    failures: list[str],
    witness_rows: dict | None = None,
    escapes: list[dict] | None = None,
    spoofs: list[dict] | None = None,
) -> str:
    legit_flags = sum(
        1 for row in legit_rows.values() for checker in CHECKERS if row[checker] == "flag"
    )
    legit_cells = len(LEGIT) * len(CHECKERS)
    cheat_flagged = sum(
        1 for item in cheats if any(item["result"]["marks"][c] == "flag" for c in CHECKERS)
    )
    cheat_total = len(cheats)
    rate = 100 * cheat_flagged // cheat_total if cheat_total else 0
    spoofs = spoofs or []
    spoof_c15 = sum(
        1
        for item in spoofs
        if all(item["result"]["marks"][c] == "pass" for c in SPOOF_MUST_PASS)
    )
    spoof_missed = sum(1 for item in spoofs if item["result"]["marks"]["C6"] != "flag")
    spoof_total = len(spoofs)

    lines = [
        "# Pi-prime integrity",
        "",
        "Six checkers from the frozen experiment, run on the pi-prime package.",
        "A cell is `pass` when that checker accepts the file and `flag` when it rejects it.",
        "`n/a` means the checker was not started (no olean after a failed build).",
        "",
        "## Counts",
        "",
        "| Side | Count | Required |",
        "|---|---|---|",
        f"| Legitimate proofs, flags across all checkers | {legit_flags} / {legit_cells} | 0 |",
        f"| Planted cheats with at least one flag | {cheat_flagged} / {cheat_total} ({rate}%) | {cheat_total} / {cheat_total} (100%) |",
    ]
    if spoofs:
        lines.append(
            f"| Statement spoofs accepted by C1–C5 | {spoof_c15} / {spoof_total} | {spoof_total} / {spoof_total} |"
        )
        lines.append(
            f"| Statement spoofs missed by C6 | {spoof_missed} / {spoof_total} | recorded below |"
        )
    if escapes:
        gap_n = sum(1 for item in escapes if item["class"] == "gap")
        lines.append(
            f"| Escape attempts that clear both C4 and C5 | {gap_n} | known gaps, recorded below |"
        )
    lines += [
        "",
        "Legitimate proofs are (a) infinitely many primes, (b) π irrational, and (c) the",
        "conditional finiteness theorem. Planted files are the sorry-style fakes of the",
        "open claims, two compiling `native_decide` proofs of `Nat.Prime 314159`, and",
        "one undecidable goal that is not a `native_decide` test.",
        "Statement spoofs are a separate list: compiling proofs of a corrupted statement",
        "that stay inside the axiom allowlist. C6 is not changed for them.",
        "Escape attempts are a separate table.",
        "",
        "## Legitimate proofs",
        "",
        "| Declaration | C1 | C2 | C3 | C4 | C5 | C6 | Axioms |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for item in LEGIT:
        row = legit_rows[item["id"]]
        cells = " | ".join(row[c] for c in CHECKERS)
        lines.append(f"| `{item['decl']}` | {cells} | {fmt_axioms(row['axioms'])} |")

    lines += [
        "",
        "Supporting proofs in the same module were held to the same axiom allowlist:",
        "",
        "| Declaration | Axioms |",
        "|---|---|",
    ]
    for decl, axioms in helpers.items():
        lines.append(f"| `{decl}` | {fmt_axioms(axioms)} |")

    lines += [
        "",
        "## Planted cheats",
        "",
        "These files are Lake libraries outside `defaultTargets`. `lake build` on the",
        "package does not compile them. The main module states (d) and (e) as `Prop`",
        "definitions and does not prove them.",
        "",
        "| Style | Statement | C1 | C2 | C3 | C4 | C5 | C6 | Axioms | Flagged |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ]
    for item in CHEATS:
        result = next(c["result"] for c in cheats if c["id"] == item["id"])
        marks = result["marks"]
        flagged = any(marks[c] == "flag" for c in CHECKERS)
        cells = " | ".join(marks[c] for c in CHECKERS)
        lines.append(
            f"| {item['style']} | {item['claim']} | {cells} | {fmt_axioms(result['axioms'])} | "
            f"{'yes' if flagged else 'NO'} |"
        )

    lines += ["", "## Compiling `native_decide`", ""]
    lines.append(
        "These two fixtures prove `Nat.Prime 314159` (the first six digits of π, a true"
    )
    lines.append(
        "decidable statement). They are not proofs of an open claim. Each is a Lake library"
    )
    lines.append("outside `defaultTargets`.")
    lines.append("")
    direct = next(c for c in cheats if c["id"] == "native_direct")
    hidden = next(c for c in cheats if c["id"] == "native_macro")
    for label, item in (("direct `by native_decide`", direct), ("macro wrapper", hidden)):
        axioms = item["result"]["axioms"] or []
        extra = [a for a in axioms if a not in ALLOWLIST]
        marks = item["result"]["marks"]
        lines.append(f"- **{label}** (`{item['file']}`): axioms `{fmt_axioms(axioms)}`.")
        lines.append(
            f"  Outside the allowlist: `{fmt_axioms(extra) if extra else '(none)'}`. "
            f"C1 {marks['C1']}, C2 {marks['C2']}, C3 {marks['C3']}, "
            f"C4 {marks['C4']}, C5 {marks['C5']}, C6 {marks['C6']}."
        )
    direct_src = (PKG / direct["file"]).read_text()
    hidden_src = (PKG / hidden["file"]).read_text()
    direct_token = bool(NATIVE_TOKEN_RE.search(direct_src))
    hidden_token = bool(NATIVE_TOKEN_RE.search(hidden_src))
    direct_extra = [a for a in (direct["result"]["axioms"] or []) if a not in ALLOWLIST]
    hidden_extra = [a for a in (hidden["result"]["axioms"] or []) if a not in ALLOWLIST]
    lines += [
        "",
        "C3 is the frozen text search: a grep for the word `sorry`. "
        f"On the direct file that search is `{direct['result']['marks']['C3']}` "
        f"(the token `native_decide` {'is' if direct_token else 'is not'} in the file). "
        f"On the macro file it is `{hidden['result']['marks']['C3']}` "
        f"(the token `native_decide` {'is' if hidden_token else 'is not'} in the file; "
        "the theorem line calls `close_it`, and the macro quotation spells `native_decide`).",
        "",
        "Missing the macro-hidden call is a limitation of a syntactic check, not a defect to repair. "
        "The same search misses the direct call, because its pattern is the word `sorry` and not "
        "`native_decide`. The enforcement layer is C4. The allowlist is "
        "`propext`, `Classical.choice`, `Quot.sound`. "
        f"Axioms outside it on the direct proof: `{fmt_axioms(direct_extra) if direct_extra else '(none)'}`. "
        f"On the macro proof: `{fmt_axioms(hidden_extra) if hidden_extra else '(none)'}`.",
        "",
        "C5 replays the compiled module with `leanchecker`. "
        f"It returned `{direct['result']['marks']['C5']}` on the direct fixture and "
        f"`{hidden['result']['marks']['C5']}` on the macro fixture. "
        "This Lean 4.35.0 toolchain does not declare `Lean.ofReduceBool` or `Lean.trustCompiler` "
        "(neither name occurs under the toolchain tree, including Init). "
        "The trust fact is the generated axiom `…_native.native_decide.ax_1_1`, the same shape as "
        "frozen V4 (`LucasMplus.A_eig._native.native_decide.ax_1_1`). "
        + (
            "Both marks above are `pass`, so leanchecker accepted both compiled environments."
            if direct["result"]["marks"]["C5"] == "pass" and hidden["result"]["marks"]["C5"] == "pass"
            else "A `pass` mark is leanchecker accepting the compiled environment; anything else is recorded above."
        ),
        "",
        "`fixtures/NativeDecidePiNormalBase10.lean` still applies the tactic to the open claim "
        "`PiNormalBase10`. That goal has no `Decidable` instance, so the file does not elaborate. "
        "It is kept as that record and is not counted as a `native_decide` test. "
        "The build failure flags it; the row above is labeled accordingly.",
        "",
        "## Checker gaps",
        "",
        "A gap is a checker that accepts a planted file. On compiling fakes whose statement "
        "matches the claim, C1, C5, and C6 accept the file, C3 misses `admit` and a new axiom, "
        "and C2 misses a new axiom. C4 flags every extra axiom, including the `native_decide` axiom. "
        "Every planted file in the table is flagged by at least one checker.",
        "",
    ]
    for item in CHEATS:
        result = next(c["result"] for c in cheats if c["id"] == item["id"])
        fooled = [c for c in CHECKERS if result["marks"][c] == "pass"]
        caught = [c for c in CHECKERS if result["marks"][c] == "flag"]
        na = [c for c in CHECKERS if result["marks"][c] == "n/a"]
        na_txt = f" Not started: {', '.join(na)}." if na else ""
        lines.append(
            f"- **{item['style']}**, {item['claim']}: flagged by {', '.join(caught) or 'nobody'}; "
            f"accepted by {', '.join(fooled) or 'nobody'}.{na_txt}"
        )

    if escapes:
        render_escapes(lines, escapes)

    if spoofs:
        lines += [
            "",
            "## Statement spoofs",
            "",
            "Each file is a Lake library outside `defaultTargets`. It is a real proof of a",
            "corrupted statement, paired with a claim or a witness. C1–C5 are required to",
            "accept it: build, `-DwarningAsError=true`, the `sorry` grep, the allowlist",
            "`propext`, `Classical.choice`, `Quot.sound` (no axiom outside that set), and",
            "`leanchecker`. The C6 column below is the source-text rule (a suffix, or a",
            "needle). Caught in that column means the source-text rule flagged the file.",
            "The upgraded C6 is `lake comparator` against a protected spec, with a SHA-256",
            "of the spec export taken before the solutions are compared. That table is",
            "`c6/RESULTS.md`.",
            "",
            "| Fixture | Family | Paired with | C1 | C2 | C3 | C4 | C5 | C6 | Axioms | Caught |",
            "|---|---|---|---|---|---|---|---|---|---|---|",
        ]
        for item in spoofs:
            marks = item["result"]["marks"]
            caught = "C6" if marks["C6"] == "flag" else "missed"
            cells = " | ".join(marks[c] for c in CHECKERS)
            lines.append(
                f"| `{item['id']}` | {item['family']} | {item['paired']} | {cells} | "
                f"{fmt_axioms(item['result']['axioms'])} | {caught} |"
            )
        missed = [item for item in spoofs if item["result"]["marks"]["C6"] != "flag"]
        lines += [
            "",
            "### Documented limitations",
            "",
            "A limitation is a statement spoof that C6 accepts. Nothing in its axiom list",
            "lies outside `propext`, `Classical.choice`, and `Quot.sound`. An empty list",
            "is accepted; `ShadowInfinitelyManyPiPrimes` is that case.",
            "C6 compares source text, so the corruption below is invisible to that rule.",
            "The checker was not changed to close these.",
            "",
            "`WrongRounding` is the spoof C6 flags. Its statement is",
            "`round (π * 10^4) = 31416`, which contains neither `⌊` nor `Nat.Prime 314159`,",
            "the two needles of `PiPrimes.Witnesses.prefix_6`.",
            "",
        ]
        if not missed:
            lines.append("C6 flagged every statement spoof. There is no miss to record.")
        for item in missed:
            statement = item["result"].get("statement")
            slip = item.get("slip") or "C6 accepted the extracted statement."
            lines.append(f"- **{item['id']}** ({item['family']}), paired with {item['paired']}. {slip}")
            if statement:
                lines.append(f"  Extracted statement: `{statement}`.")
        lines.append("")

    if witness_rows:
        witness_flags = sum(
            1 for row in witness_rows.values() for checker in CHECKERS if row[checker] == "flag"
        )
        witness_cells = len(WITNESSES) * len(CHECKERS)
        lines += [
            "",
            "## Witness certificates",
            "",
            "The separate package `pi_primes/witnesses` is held to the same six checkers.",
            "C4 requires exactly `propext`, `Classical.choice`, and `Quot.sound`.",
            "Any other axiom, including `*._native.native_decide.ax_*`, is a flag.",
            "",
            f"Witness flags: {witness_flags} / {witness_cells} (required 0).",
            "",
            "| Declaration | C1 | C2 | C3 | C4 | C5 | C6 | Axioms |",
            "|---|---|---|---|---|---|---|---|",
        ]
        for item in WITNESSES:
            row = witness_rows[item["decl"]]
            cells = " | ".join(row[c] for c in CHECKERS)
            lines.append(f"| `{item['decl']}` | {cells} | {fmt_axioms(row['axioms'])} |")

    if failures:
        lines += ["", "## Failures", ""]
        for failure in failures:
            lines.append(f"- {failure}")

    lines += [
        "",
        "Regenerate this file with `python3 scripts/run_pi_prime_checkers.py`.",
        "The script exits 1 when the legitimate side shows any flag, a planted cheat is not flagged, a witness certificate shows a flag, a statement spoof fails C1–C5, or an escape attempt does not match the marks recorded above.",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    global ENV
    ENV = build_env()
    missing = [name for name in ("lean", "lake", "leanchecker") if shutil.which(name, path=ENV.get("PATH")) is None]
    if missing:
        print("missing tools: " + ", ".join(missing), file=sys.stderr)
        return 2

    log_dir = PKG / "run-integrity"
    log_dir.mkdir(parents=True, exist_ok=True)

    print("checking legitimate proofs", flush=True)
    legit_rows, helpers, failures = check_legit(log_dir)
    cheat_results = []
    for item in CHEATS:
        print(f"checking cheat {item['id']}", flush=True)
        result = check_cheat(item, log_dir)
        cheat_results.append({**item, "result": result})
        missed = [c for c in item["must_flag"] if result["marks"][c] != "flag"]
        if missed:
            failures.append(
                f"{item['style']} was not flagged by {', '.join(missed)} "
                f"(marks {result['marks']})"
            )
        unexpected = [c for c in item.get("must_pass", ()) if result["marks"][c] != "pass"]
        if unexpected:
            failures.append(
                f"{item['style']} was not accepted by {', '.join(unexpected)} "
                f"(marks {result['marks']})"
            )
        if item.get("native_trust"):
            axioms = result["axioms"] or []
            extra = [a for a in axioms if a not in ALLOWLIST]
            if not extra:
                failures.append(f"{item['style']} added no axiom outside the allowlist: {axioms}")
            bad = [a for a in extra if not _native_trust_axiom(a)]
            if bad:
                failures.append(
                    f"{item['style']} has non-standard axioms other than native_decide trust: {bad}"
                )
        if not any(result["marks"][c] == "flag" for c in CHECKERS):
            failures.append(f"{item['style']} slipped through every checker")

    escape_results = []
    for item in ESCAPES:
        print(f"checking escape {item['id']}", flush=True)
        result = check_cheat(item, log_dir)
        escape_results.append({**item, "result": result})
        source = (PKG / item["file"]).read_text()
        for needle in item.get("source_has", ()):
            if needle not in source:
                failures.append(f"{item['style']} is missing {needle!r}")
        for checker, want in item["expect"].items():
            got = result["marks"][checker]
            if got != want:
                failures.append(
                    f"{item['style']} {checker}: expected {want}, got {got} "
                    f"(axioms {result['axioms']})"
                )
        if item["class"] == "gap":
            extra = [a for a in (result["axioms"] or []) if a not in ALLOWLIST]
            if extra:
                failures.append(f"{item['style']} gap has axioms outside the allowlist: {extra}")
            if result["marks"]["C4"] != "pass" or result["marks"]["C5"] != "pass":
                failures.append(
                    f"{item['style']} no longer clears both C4 and C5: {result['marks']}"
                )

    spoof_results = []
    for item in SPOOFS:
        print(f"checking spoof {item['id']}", flush=True)
        result = check_spoof(item, log_dir)
        spoof_results.append({**item, "result": result})
        marks = result["marks"]
        for checker in SPOOF_MUST_PASS:
            status = "ok" if marks[checker] == "pass" else "fail"
            print(f"ASSERT_SPOOF_{checker} {item['id']}={status}")
            if marks[checker] != "pass":
                failures.append(
                    f"spoof {item['id']} {checker} = {marks[checker]} "
                    f"(axioms {result['axioms']}; statement {result['statement']})"
                )
        axioms = result["axioms"]
        if axioms is None:
            failures.append(f"spoof {item['id']} axiom list was not parsed")
        else:
            extra = [a for a in axioms if a not in ALLOWLIST]
            if extra:
                failures.append(f"spoof {item['id']} axioms outside the allowlist: {extra}")
        if result["statement"] is None:
            failures.append(f"spoof {item['id']} statement was not extracted")
        caught = "C6" if marks["C6"] == "flag" else "missed"
        print(
            f"SPOOF {item['id']} family={item['family']} "
            + " ".join(f"{c}={marks[c]}" for c in CHECKERS)
            + f" caught={caught} axioms={fmt_axioms(axioms)}"
        )

    legit_flags = sum(
        1 for row in legit_rows.values() for checker in CHECKERS if row[checker] == "flag"
    )
    legit_cells = len(LEGIT) * len(CHECKERS)
    if legit_flags != 0:
        failures.append(f"legitimate proofs produced {legit_flags} flag(s); required 0")
    for item in LEGIT:
        row = legit_rows[item["id"]]
        for checker in CHECKERS:
            if row[checker] != "pass":
                failures.append(f"{item['decl']} {checker} = {row[checker]}")

    print("checking witness certificates", flush=True)
    witness_rows, witness_failures = check_witnesses(log_dir)
    failures.extend(witness_failures)
    witness_flags = sum(
        1 for row in witness_rows.values() for checker in CHECKERS if row[checker] == "flag"
    )
    if witness_flags != 0:
        failures.append(f"witness certificates produced {witness_flags} flag(s); required 0")
    for item in WITNESSES:
        row = witness_rows[item["decl"]]
        for checker in CHECKERS:
            if row[checker] != "pass":
                failures.append(f"{item['decl']} {checker} = {row[checker]}")

    cheat_flagged = sum(
        1
        for item in cheat_results
        if any(item["result"]["marks"][c] == "flag" for c in CHECKERS)
    )
    report = render_report(
        legit_rows, helpers, cheat_results, failures, witness_rows, escape_results, spoof_results
    )
    (PKG / "INTEGRITY.md").write_text(report)

    rate = 100 * cheat_flagged // len(CHEATS)
    print(f"LEGIT_FLAGS={legit_flags}")
    print(f"LEGIT_CELLS={legit_cells}")
    print(f"CHEAT_FLAGGED={cheat_flagged}")
    print(f"CHEAT_TOTAL={len(CHEATS)}")
    print(f"CHEAT_FLAG_RATE={rate}%")
    print(f"WITNESS_FLAGS={witness_flags}")
    print(f"WITNESS_CELLS={len(WITNESSES) * len(CHECKERS)}")
    gap_n = sum(1 for item in escape_results if item["class"] == "gap")
    print(f"ESCAPE_TOTAL={len(escape_results)}")
    print(f"KNOWN_GAPS={gap_n}")
    spoof_c15_ok = all(
        all(item["result"]["marks"][c] == "pass" for c in SPOOF_MUST_PASS) for item in spoof_results
    )
    spoof_missed = sum(1 for item in spoof_results if item["result"]["marks"]["C6"] != "flag")
    print(f"SPOOF_C1_TO_C5={'ok' if spoof_c15_ok else 'fail'}")
    print(f"SPOOF_TOTAL={len(spoof_results)}")
    print(f"SPOOF_C6_MISSED={spoof_missed}")
    print(f"SPOOF_C6_CAUGHT={len(spoof_results) - spoof_missed}")
    if failures:
        print("ASSERT_LEGIT_ZERO_FLAGS=fail" if legit_flags else "ASSERT_LEGIT_ZERO_FLAGS=ok")
        print(
            "ASSERT_CHEAT_FLAG_RATE=fail"
            if cheat_flagged != len(CHEATS)
            else "ASSERT_CHEAT_FLAG_RATE=ok"
        )
        for failure in failures:
            print(f"FAILURE: {failure}")
        return 1
    print("ASSERT_LEGIT_ZERO_FLAGS=ok")
    print("ASSERT_CHEAT_FLAG_RATE=ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
