import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Qubit pure state: concept (the density operator) versus representation (a unit vector)

Seed test pair for the *physics* carry-over of the prose-to-declaration
pairing question. Source of the question: Yin, Taylor, Englund, Koppens,
"Autonomous formalisation of finite-dimensional quantum mechanics grounded in
axiomatic foundations", arXiv:2612.02353.

This file is NOT taken from that paper's library (AxQM) and does not use its
postulate layer. It is a minimal, self-contained re-statement, written here,
of a distinction the paper draws in prose:

* Postulate 1 (paper, "Library design"): "its state is a density operator on
  that space, a positive operator of trace one. Pure states are unit vectors."
* Errata table (paper, Extended Data Table 1, Ex. 10.38, p. 461 of Nielsen & Chuang): agreement on
  conjugates "fixes `U` only up to a global phase ... so `U = V` fails".

## The prose claim being paired

A unit vector `ψ` in `ℂ²` *represents* a pure state of a qubit; the state
itself (the concept) is the density operator `|ψ⟩⟨ψ|`. Two unit vectors that
differ by a global phase `e^{iθ}` represent the same physical state.

## What is proved

* `QubitPhaseInvariance.pureDensity_phase_smul` (the PAIRED declaration): the
  density operator is unchanged by a global phase on the vector.
* `QubitPhaseInvariance.pureDensity_trace_one`: a normalised vector gives a
  trace-one density matrix (sanity check that `pureDensity` is a state).
* `QubitPhaseInvariance.neg_ne_self`: the representation is not injective on
  states, i.e. `ψ` and `-ψ` are different vectors for the same state.

## Unfaithful variant (kept, compiles, proved, but does NOT say the claim)

* `QubitPhaseInvariance.Unfaithful.norm_phase_smul`: the *norm* of the vector
  is phase-invariant. True and provable, and reads like "global phase does not
  matter", but it is a statement about the representation (a vector quantity),
  not about the state. It would also hold if `pureDensity` were any function
  at all, so it carries no trace of the physical concept.

## What is NOT proved

* Nothing about the paper's AxQM library, its `State` structure, or its
  grounding linters. `pureDensity` here is a plain matrix definition, not a
  bundled postulate-layer object, so this file itself is "ungrounded" in the
  paper's sense.
* No claim about mixed states, multi-qubit systems, or unitary-up-to-phase
  (the Ex. 10.38 statement itself).
-/

open scoped ComplexConjugate

namespace QubitPhaseInvariance

/-- Representation: a vector in `ℂ²`. -/
abbrev Vec := EuclideanSpace ℂ (Fin 2)

/-- Concept (as a matrix): the density operator `|ψ⟩⟨ψ|` of the pure state
that the vector `ψ` represents. For normalised `ψ` this is positive with
trace one. -/
def pureDensity (ψ : Vec) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (fun i => ψ i) (fun j => conj (ψ j))

/-- PAIRED declaration. Global phase: multiplying the vector by `e^{iθ}`
leaves the density operator (the physical state) unchanged. -/
theorem pureDensity_phase_smul (ψ : Vec) (θ : ℝ) :
    pureDensity ((Complex.exp (θ * Complex.I)) • ψ) = pureDensity ψ := by
  ext i j
  simp only [pureDensity, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, map_mul]
  have h : Complex.exp (θ * Complex.I) * conj (Complex.exp (θ * Complex.I)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal, mul_comm]
  calc Complex.exp (θ * Complex.I) * ψ i * (conj (Complex.exp (θ * Complex.I)) * conj (ψ j))
      = (Complex.exp (θ * Complex.I) * conj (Complex.exp (θ * Complex.I))) * (ψ i * conj (ψ j)) := by ring
    _ = ψ i * conj (ψ j) := by rw [h, one_mul]

/-- Sanity check: for a normalised vector the density matrix has trace one. -/
theorem pureDensity_trace_one (ψ : Vec) (hψ : ‖ψ‖ = 1) :
    (pureDensity ψ).trace = 1 := by
  have h := EuclideanSpace.norm_sq_eq ψ
  rw [hψ] at h
  simp only [Fin.sum_univ_two] at h
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag, pureDensity, Matrix.vecMulVec_apply,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h' : ((‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; simp
  push_cast at h' ⊢
  exact h'

/-- The representation is not injective on states: `ψ` and `-ψ` differ as
vectors (for `ψ ≠ 0`) although they represent the same state. -/
theorem neg_ne_self (ψ : Vec) (hψ : ψ ≠ 0) : -ψ ≠ ψ := by
  intro h
  apply hψ
  have h2 : (2 : ℂ) • ψ = 0 := by
    calc (2 : ℂ) • ψ = ψ - (-ψ) := by rw [two_smul, sub_neg_eq_add]
      _ = 0 := by rw [h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

namespace Unfaithful

/-- UNFAITHFUL transcription. Provable and phase-themed, but it is about the
norm of the representing vector, not about the state. -/
theorem norm_phase_smul (ψ : Vec) (θ : ℝ) :
    ‖(Complex.exp (θ * Complex.I)) • ψ‖ = ‖ψ‖ := by
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

end Unfaithful

end QubitPhaseInvariance
