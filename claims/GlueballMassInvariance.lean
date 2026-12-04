import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic


/-!
# Glueball mass invariance under change of probe (abstract spectral model)

This file formalizes a *reframed* claim: once a lattice Yang–Mills ensemble
is fixed, the lightest `0++` mass extracted from a correlator as
`lim_{t→∞} -log(C(t+1)/C(t))` is the same for every probe with nonzero
overlap on that state. Apparent shifts between probes are estimator bias
(finite-time excited-state contamination, or finite statistics), not a
change in the physical gap.

This is NOT the original claim that “observation renders the gap.”

## What is proved

* `correlator_pos`: with nonnegative weights and at least one positive
  overlap, the correlator is positive at every Euclidean time, so the
  effective-mass sequence is well-defined.
* `tendsto_effectiveMass`: in a finite-dimensional spectral model, the
  effective mass ` -log(C(t+1)/C(t)) ` tends to the smallest energy with
  positive weight.
* `extractedMass_independent_of_probe`: any two probes on the same
  spectrum whose lightest contributing energy is the same `0++`
  ground-state energy therefore have the same extracted-mass limit.

## What is NOT proved

* Existence of a transfer matrix, a mass gap, or a `0++` glueball state
  for the `SU(N)` (in particular `SU(3)`) Wilson measure, anisotropic or
  not. `su3Wilson_glueballMass_probeInvariance` is now a *conditional*
  theorem: it has no `sorry`, but it takes the packet
  `ShenGapHypotheses μ` as an ASSUMED hypothesis (finite `0++` spectrum,
  `Δ > 0`, two probes with ground-state overlap). The packet is not
  formalized from, and not stated by, Shen.
* Shen (arXiv:2611.39042) proves plaquette-covariance clustering and
  Gibbs uniqueness on the lattice only when some orientation couplings
  are extremely small (`b*(4) ≈ 3e-11`); no transfer matrix, spectrum or
  overlap statement. That result is not used or formalized here, and it
  does not prove the Jaffe–Witten problem.
* Infinite-dimensional Hilbert space, continuous spectrum, or the
  identification of lattice operators with the vectors of the model.
* Any statement about continuum Yang–Mills or the Millennium mass gap.
-/

open Finset Real Filter Topology

namespace GlueballMassInvariance

/-! ## Finite-dimensional transfer-matrix spectrum -/

/-- Energies of a finite transfer-matrix decomposition (vacuum already
subtracted, or working in a fixed sector). -/
structure EnergySpectrum (n : ℕ) where
  E : Fin n → ℝ

/-- A probe: nonnegative weights `a i` playing the role of squared
overlaps `|⟨i|O|vac⟩|²` (or `|⟨i|ψ⟩|²`) on the states of `S`.
`has_overlap` only asks that *some* state contributes; the `0++`
ground-state condition is `HasGroundOverlap` below. -/
structure Probe (n : ℕ) (S : EnergySpectrum n) where
  a : Fin n → ℝ
  a_nonneg : ∀ i, 0 ≤ a i
  has_overlap : ∃ i, 0 < a i

namespace Probe

variable {n : ℕ} {S : EnergySpectrum n} (P : Probe n S)

/-- States with strictly positive weight. -/
noncomputable def support : Finset (Fin n) := univ.filter (fun i => 0 < P.a i)

lemma support_nonempty : P.support.Nonempty := by
  obtain ⟨i, hi⟩ := P.has_overlap
  exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩

lemma mem_support {i : Fin n} : i ∈ P.support ↔ 0 < P.a i := by
  simp [support]

/-- Lightest energy that actually contributes to this probe's
correlator. -/
noncomputable def minE : ℝ := P.support.inf' P.support_nonempty S.E

lemma minE_le {i : Fin n} (hi : i ∈ P.support) : P.minE ≤ S.E i :=
  inf'_le _ hi

lemma exists_mem_minE : ∃ i ∈ P.support, S.E i = P.minE := by
  obtain ⟨i, hi, hle⟩ := P.support.exists_min_image S.E P.support_nonempty
  refine ⟨i, hi, le_antisymm ?_ (P.minE_le hi)⟩
  exact le_inf' _ _ hle

/-- The Euclidean correlator `C(t) = ∑_i a_i exp(-E_i t)`. -/
noncomputable def C (t : ℕ) : ℝ :=
  ∑ i : Fin n, P.a i * exp (-(S.E i) * (t : ℝ))

lemma C_pos (t : ℕ) : 0 < P.C t := by
  obtain ⟨i, hi⟩ := P.has_overlap
  have hterm : 0 < P.a i * exp (-(S.E i) * (t : ℝ)) :=
    mul_pos hi (exp_pos _)
  refine sum_pos' (fun j _ => mul_nonneg (P.a_nonneg j) (exp_pos _).le) ?_
  exact ⟨i, mem_univ i, hterm⟩

/-- The effective mass at Euclidean time `t`. Well-defined because
`C` is positive at every `t`. -/
noncomputable def effectiveMass (t : ℕ) : ℝ :=
  -log (P.C (t + 1) / P.C t)

lemma exp_split (E Δ : ℝ) (t : ℕ) :
    exp (-E * (t : ℝ)) = exp (-Δ * (t : ℝ)) * exp (-(E - Δ) * (t : ℝ)) := by
  have h : -E * (t : ℝ) = -Δ * (t : ℝ) + -(E - Δ) * (t : ℝ) := by ring
  rw [h, exp_add]

/-- Factor `C(t) = exp(-minE·t) · factor(t)`. -/
noncomputable def factor (t : ℕ) : ℝ :=
  ∑ i : Fin n, P.a i * exp (-(S.E i - P.minE) * (t : ℝ))

lemma C_eq_factor (t : ℕ) :
    P.C t = exp (-P.minE * (t : ℝ)) * P.factor t := by
  simp only [C, factor, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, exp_split (S.E i) P.minE t]
  ring

noncomputable def groundSet : Finset (Fin n) := P.support.filter (fun i => S.E i = P.minE)

noncomputable def heavySet : Finset (Fin n) := P.support.filter (fun i => P.minE < S.E i)

lemma support_eq_union : P.support = P.groundSet ∪ P.heavySet := by
  ext i
  simp only [groundSet, heavySet, mem_union, mem_filter]
  constructor
  · intro hi
    have hle : P.minE ≤ S.E i := P.minE_le hi
    rcases eq_or_lt_of_le hle with h | h
    · exact Or.inl ⟨hi, h.symm⟩
    · exact Or.inr ⟨hi, h⟩
  · intro h
    rcases h with h | h
    · exact h.1
    · exact h.1

lemma disjoint_ground_heavy : Disjoint P.groundSet P.heavySet := by
  refine disjoint_left.2 fun i hiA hiB => ?_
  have h1 : S.E i = P.minE := (mem_filter.1 hiA).2
  have h2 : P.minE < S.E i := (mem_filter.1 hiB).2
  exact lt_irrefl _ (h1 ▸ h2)

noncomputable def groundWeight : ℝ := ∑ i ∈ P.groundSet, P.a i

noncomputable def remainder (t : ℕ) : ℝ :=
  ∑ i ∈ P.heavySet, P.a i * exp (-(S.E i - P.minE) * (t : ℝ))

lemma term_zero_of_not_support {i : Fin n} (hi : i ∉ P.support) (t : ℕ) :
    P.a i * exp (-(S.E i - P.minE) * (t : ℝ)) = 0 := by
  have : ¬ 0 < P.a i := by
    simpa [mem_support] using hi
  have ha : P.a i = 0 := le_antisymm (le_of_not_gt this) (P.a_nonneg i)
  simp [ha]

lemma factor_eq_ground_add_remainder (t : ℕ) :
    P.factor t = P.groundWeight + P.remainder t := by
  have hsum : P.factor t =
      ∑ i ∈ P.support, P.a i * exp (-(S.E i - P.minE) * (t : ℝ)) := by
    set f := fun i : Fin n => P.a i * exp (-(S.E i - P.minE) * (t : ℝ))
    unfold factor
    change ∑ i, f i = ∑ i ∈ P.support, f i
    have hz : ∑ i ∈ P.supportᶜ, f i = 0 :=
      sum_eq_zero fun i hi => P.term_zero_of_not_support (by simpa using hi) t
    rw [← sum_add_sum_compl (s := P.support) (f := f), hz, add_zero]
  have hunion : P.support = P.groundSet ∪ P.heavySet := P.support_eq_union
  rw [hsum, hunion, sum_union P.disjoint_ground_heavy]
  unfold groundWeight remainder
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hE : S.E i = P.minE := (mem_filter.1 hi).2
  simp [hE]

lemma groundSet_nonempty : P.groundSet.Nonempty := by
  obtain ⟨i, hi, hE⟩ := P.exists_mem_minE
  exact ⟨i, mem_filter.2 ⟨hi, hE⟩⟩

lemma groundWeight_pos : 0 < P.groundWeight := by
  obtain ⟨i, hi⟩ := P.groundSet_nonempty
  have hsup : i ∈ P.support := (mem_filter.1 hi).1
  have ha : 0 < P.a i := P.mem_support.1 hsup
  refine sum_pos' (fun j hj => P.a_nonneg j) ⟨i, hi, ha⟩

lemma remainder_nonneg (t : ℕ) : 0 ≤ P.remainder t := by
  refine sum_nonneg fun i _ => mul_nonneg (P.a_nonneg i) (exp_pos _).le

lemma factor_pos (t : ℕ) : 0 < P.factor t := by
  rw [P.factor_eq_ground_add_remainder t]
  exact lt_of_lt_of_le P.groundWeight_pos (le_add_of_nonneg_right (P.remainder_nonneg t))

lemma tendsto_exp_neg_nat {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℕ => exp (-δ * (t : ℝ))) atTop (nhds 0) := by
  have hmul : Tendsto (fun t : ℕ => δ * (t : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop
  have hneg : Tendsto (fun t : ℕ => -(δ * (t : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hneg' : Tendsto (fun t : ℕ => -δ * (t : ℝ)) atTop atBot := by
    exact hneg.congr fun t => (neg_mul δ (t : ℝ)).symm
  exact tendsto_exp_atBot.comp hneg'

lemma remainder_tendsto_zero : Tendsto P.remainder atTop (nhds 0) := by
  by_cases hempty : P.heavySet.Nonempty
  · let δ := P.heavySet.inf' hempty (fun i => S.E i - P.minE)
    have hδ : 0 < δ := by
      obtain ⟨j, hj, hmin⟩ :=
        P.heavySet.exists_min_image (fun k => S.E k - P.minE) hempty
      have hδeq : δ = S.E j - P.minE :=
        le_antisymm (inf'_le _ hj) (le_inf' _ _ hmin)
      have : 0 < S.E j - P.minE := sub_pos.2 (mem_filter.1 hj).2
      exact hδeq ▸ this
    -- remainder ≤ (∑ a) * exp(-δ t)
    have hbound : ∀ t, P.remainder t ≤ (∑ i : Fin n, P.a i) * exp (-δ * (t : ℝ)) := by
      intro t
      have hterm : ∀ i ∈ P.heavySet,
          P.a i * exp (-(S.E i - P.minE) * (t : ℝ)) ≤
            P.a i * exp (-δ * (t : ℝ)) := by
        intro i hi
        have hδle : δ ≤ S.E i - P.minE := inf'_le _ hi
        have : -(S.E i - P.minE) * (t : ℝ) ≤ -δ * (t : ℝ) := by
          have : - (S.E i - P.minE) ≤ -δ := neg_le_neg hδle
          nlinarith
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 this) (P.a_nonneg i)
      have hsum : P.remainder t ≤ ∑ i ∈ P.heavySet, P.a i * exp (-δ * (t : ℝ)) :=
        sum_le_sum hterm
      have hsum2 : (∑ i ∈ P.heavySet, P.a i * exp (-δ * (t : ℝ))) =
          (∑ i ∈ P.heavySet, P.a i) * exp (-δ * (t : ℝ)) := by
        simp [sum_mul]
      have hsub : (∑ i ∈ P.heavySet, P.a i) ≤ ∑ i : Fin n, P.a i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => P.a_nonneg i
      have hrest : (∑ i ∈ P.heavySet, P.a i) * exp (-δ * (t : ℝ)) ≤
          (∑ i : Fin n, P.a i) * exp (-δ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hsub (exp_pos _).le
      linarith
    have htend : Tendsto (fun t : ℕ => (∑ i : Fin n, P.a i) * exp (-δ * (t : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_exp_neg_nat hδ))
    -- 0 ≤ rem t ≤ bound t → 0, so rem → 0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds htend (fun t => P.remainder_nonneg t) hbound
  · -- no heavy states: remainder is an empty sum
    have : P.heavySet = ∅ := not_nonempty_iff_eq_empty.1 hempty
    have : P.remainder = fun _ => 0 := by
      funext t
      simp [remainder, this]
    simp [this]

lemma factor_tendsto_groundWeight :
    Tendsto P.factor atTop (nhds P.groundWeight) := by
  have h : Tendsto (fun t => P.groundWeight + P.remainder t) atTop
      (nhds (P.groundWeight + 0)) :=
    tendsto_const_nhds.add P.remainder_tendsto_zero
  simp only [add_zero] at h
  exact h.congr fun t => (P.factor_eq_ground_add_remainder t).symm

lemma C_ratio (t : ℕ) :
    P.C (t + 1) / P.C t =
      exp (-P.minE) * (P.factor (t + 1) / P.factor t) := by
  have h0 : P.C t ≠ 0 := (P.C_pos t).ne'
  have hf : P.factor t ≠ 0 := (P.factor_pos t).ne'
  have hf1 : P.factor (t + 1) ≠ 0 := (P.factor_pos (t + 1)).ne'
  have hexp : exp (-P.minE * (t : ℝ)) ≠ 0 := (exp_pos _).ne'
  rw [P.C_eq_factor t, P.C_eq_factor (t + 1)]
  have hpow : exp (-P.minE * ((t + 1 : ℕ) : ℝ)) / exp (-P.minE * (t : ℝ)) =
      exp (-P.minE) := by
    have : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by simp
    rw [this, mul_add, exp_add]
    have : exp (-P.minE * (t : ℝ)) ≠ 0 := (exp_pos _).ne'
    field_simp
  calc
    exp (-P.minE * ((t + 1 : ℕ) : ℝ)) * P.factor (t + 1) /
        (exp (-P.minE * (t : ℝ)) * P.factor t)
        = (exp (-P.minE * ((t + 1 : ℕ) : ℝ)) / exp (-P.minE * (t : ℝ))) *
            (P.factor (t + 1) / P.factor t) := by field_simp
    _ = exp (-P.minE) * (P.factor (t + 1) / P.factor t) := by rw [hpow]

/-- The effective mass tends to the lightest contributing energy. -/
theorem tendsto_effectiveMass :
    Tendsto P.effectiveMass atTop (nhds P.minE) := by
  have hC : ∀ t, P.effectiveMass t =
      P.minE - log (P.factor (t + 1) / P.factor t) := by
    intro t
    have hpos : 0 < P.C (t + 1) / P.C t :=
      div_pos (P.C_pos (t + 1)) (P.C_pos t)
    have hfpos : 0 < P.factor (t + 1) / P.factor t :=
      div_pos (P.factor_pos (t + 1)) (P.factor_pos t)
    have hexp : 0 < exp (-P.minE) := exp_pos _
    unfold effectiveMass
    rw [P.C_ratio t, log_mul hexp.ne' hfpos.ne', log_exp]
    ring
  -- factor → groundWeight > 0, so the ratio → 1 and log → 0
  have htA : Tendsto P.factor atTop (nhds P.groundWeight) :=
    P.factor_tendsto_groundWeight
  have htA1 : Tendsto (fun t : ℕ => P.factor (t + 1)) atTop (nhds P.groundWeight) :=
    htA.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun t : ℕ => P.factor (t + 1) / P.factor t)
      atTop (nhds (P.groundWeight / P.groundWeight)) :=
    Tendsto.div htA1 htA P.groundWeight_pos.ne'
  have h1 : P.groundWeight / P.groundWeight = 1 :=
    div_self P.groundWeight_pos.ne'
  have hratio1 : Tendsto (fun t : ℕ => P.factor (t + 1) / P.factor t)
      atTop (nhds (1 : ℝ)) := by
    simpa [h1] using hratio
  have hlog : Tendsto (fun t : ℕ => log (P.factor (t + 1) / P.factor t))
      atTop (nhds 0) := by
    have hcont : Tendsto Real.log (nhds (1 : ℝ)) (nhds 0) := by
      have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto
      simpa [log_one] using this
    exact hcont.comp hratio1
  have hseq : Tendsto (fun t : ℕ => P.minE - log (P.factor (t + 1) / P.factor t))
      atTop (nhds P.minE) := by
    simpa using tendsto_const_nhds.sub hlog
  exact hseq.congr fun t => (hC t).symm

end Probe

/-! ## Probe-independence of the extracted mass -/

/-- A probe has nonzero overlap with the `0++` ground state of energy `Δ`
and with no lighter state: its lightest contributing energy is exactly
`Δ`. -/
def HasGroundOverlap {n : ℕ} {S : EnergySpectrum n} (P : Probe n S) (Δ : ℝ) : Prop :=
  P.minE = Δ

/-- The extracted-mass limit is `Δ` for every probe whose lightest
contributing energy is the `0++` ground-state energy `Δ`. In particular
it is the same for any two such probes. -/
theorem extractedMass_independent_of_probe
    {n : ℕ} {S : EnergySpectrum n} (A B : Probe n S) {Δ : ℝ}
    (hA : HasGroundOverlap A Δ) (hB : HasGroundOverlap B Δ) :
    Tendsto A.effectiveMass atTop (nhds Δ) ∧
      Tendsto B.effectiveMass atTop (nhds Δ) := by
  dsimp [HasGroundOverlap] at hA hB
  exact ⟨hA ▸ A.tendsto_effectiveMass, hB ▸ B.tendsto_effectiveMass⟩

/-! ## Instantiation to the SU(3) Wilson measure (conditional, hypotheses ASSUMED) -/

/-- A name for a fixed, unformalized `SU(3)` Wilson ensemble in the Shen
setting (per-orientation couplings, a finite free-boundary box or, when
it exists, the unique infinite-volume Gibbs measure of
arXiv:2611.39042). This type is a tag, not a construction of the
measure: nothing below actually depends on which `μ` is given. -/
structure SU3ShenEnsemble where
  dummy : PUnit := ⟨⟩

/-- `S` is a finite `0++`-sector spectrum whose lowest energy is `Δ`: some
state has energy exactly `Δ` and no state is lighter. This is a plain
definition (it was previously an uninterpreted Lean `axiom`). It is a
property of the abstract list of energies `S` only; it does not mention
`μ`, so it is not connected to the Wilson measure except through the
assumed packet `ShenGapHypotheses`. -/
def Is0ppTransferSpectrum (_μ : SU3ShenEnsemble)
    {n : ℕ} (S : EnergySpectrum n) (Δ : ℝ) : Prop :=
  (∃ i, S.E i = Δ) ∧ ∀ j, Δ ≤ S.E j

/-- **ASSUMED, NOT PROVED, AND NOT STATED IN THIS FORM BY SHEN.**
The minimal "Shen-type gap" packet that the probe-independence lemmas
need for an ensemble `μ`:

* a finite transfer-matrix decomposition `S` of a `0++` sector, whose
  lowest energy is `Δ` (`Is0ppTransferSpectrum`);
* a strictly positive lowest energy `Δ > 0` (vacuum subtracted);
* two local gauge-invariant probes `probeA`, `probeB`, each with nonzero
  overlap on the ground state and none on a lighter state.

Nothing in arXiv:2611.39042 states or implies this packet (see the doc
comment of `su3Wilson_glueballMass_probeInvariance`). It is a hypothesis
type: no instance is constructed anywhere in this file. -/
structure ShenGapHypotheses (μ : SU3ShenEnsemble) where
  n : ℕ
  S : EnergySpectrum n
  Δ : ℝ
  spectrum : Is0ppTransferSpectrum μ S Δ
  Δ_pos : 0 < Δ
  probeA : Probe n S
  probeB : Probe n S
  overlapA : HasGroundOverlap probeA Δ
  overlapB : HasGroundOverlap probeB Δ

/-- **Reframed 'estimator bias' claim, not 'observation renders the gap'
-- now CONDITIONAL on assumed gap hypotheses.**

Given the assumed packet `ShenGapHypotheses μ` (a finite `0++`
transfer-matrix spectrum with lowest energy `Δ > 0` and two probes with
nonzero ground-state overlap), the effective mass
`-log(C(t+1)/C(t))` of *any* two probes with nonzero overlap on that
ground state (and none on a lighter state) tends to the same `Δ`.
Apparent shifts between probes are then estimator bias from finite-time
excited-state contamination or finite statistics, not a change in the
physical gap. This does **not** assert that observation, coarse-graining
or the choice of probe creates or moves the gap.

**What changed.** The former `sorry` is gone, but not because anything
about `SU(3)` was proved. The statement is now an implication whose
hypothesis `hShen : ShenGapHypotheses μ` is ASSUMED, not formalized.
The proof is: take the witnesses out of `hShen`, then apply the already
proved `extractedMass_independent_of_probe`. The theorem is therefore
only as strong as the hypothesis, and the hypothesis is exactly the
unproved realization statement.

**What Shen (arXiv:2611.39042) actually proves, and what it does not.**
Shen proves, for the Wilson measure on `Z^n` boxes with free boundary
and per-orientation couplings, (i) a volume-uniform exponential
covariance bound `|Cov(W_p, W_p')| ≤ C N² e^{-m d(p,p')}` for plaquette
traces, `m = (1/2) log 2` in lattice units (Thms 1.1, 1.2), and (ii)
uniqueness of the infinite-volume Gibbs (DLR) measure (Thm 6.1). Both
need some plaquette orientations to have extremely small coupling:
`N² β ≤ b*`, with explicit conservative values `b*(3) ≈ 4e-9` and
`b*(4) ≈ 3e-11`. These are lattice clustering / Gibbs-uniqueness
statements at fixed lattice spacing. Shen does NOT state a transfer
matrix, reflection positivity, a Hilbert-space spectrum, a `0++`
sector, a lowest eigenvalue, or any ground-state overlap; the paper
contains no such statement. Turning a covariance bound into a
transfer-matrix gap would need an additional argument (a reflection-
positive transfer matrix for the anisotropic action, clustering for a
cyclic set of observables, and so on) that is not carried out here or,
to my reading, in the paper. A covariance upper bound also cannot give
a *nonzero* overlap of a probe with the ground state, and the "finite"
transfer matrix is a modelling truncation (the actual one acts on an
infinite-dimensional `L²` of a compact group). So `ShenGapHypotheses`
goes beyond what Shen states.

**What this does not prove.** It does not prove the Jaffe–Witten
Yang–Mills existence and mass-gap problem: no continuum limit, no
`R^4` theory, no renormalized physical mass. `SU3ShenEnsemble` is an
empty tag, so the hypothesis is not even tied to a specific measure.
The couplings Shen needs are not those of any physical or standard
anisotropic working point. -/
theorem su3Wilson_glueballMass_probeInvariance (μ : SU3ShenEnsemble)
    (hShen : ShenGapHypotheses μ) :
    ∃ (n : ℕ) (S : EnergySpectrum n) (Δ : ℝ),
      Is0ppTransferSpectrum μ S Δ ∧
        0 < Δ ∧
          ∀ (A B : Probe n S),
            HasGroundOverlap A Δ → HasGroundOverlap B Δ →
              Tendsto A.effectiveMass atTop (nhds Δ) ∧
                Tendsto B.effectiveMass atTop (nhds Δ) :=
  ⟨hShen.n, hShen.S, hShen.Δ, hShen.spectrum, hShen.Δ_pos,
    fun A B hA hB => extractedMass_independent_of_probe A B hA hB⟩

end GlueballMassInvariance
