# Claim: a global phase on the state vector does not change the physical state

**Pairs with:** `QubitPhaseInvariance.pureDensity_phase_smul`, in `QubitPhaseInvariance.lean`.

**Source of the question:** Yin, Taylor, Englund, Koppens, *Autonomous formalisation of finite-dimensional quantum mechanics grounded in axiomatic foundations*, arXiv:2612.02353. This is a single seed example for the physics carry-over of the prose-to-declaration pairing question: does the Lean say what the physics means, and does it keep a concept separate from its representation?

## The claim

A unit vector `ψ` in `ℂ²` is a *representation* of a pure state of a qubit. The *concept*, the physical state, is the density operator `|ψ⟩⟨ψ|`. Two unit vectors that differ by a global phase `e^{iθ}` are different vectors but the same physical state, because `|e^{iθ}ψ⟩⟨e^{iθ}ψ| = |ψ⟩⟨ψ|`.

## Where the paper says this (quoted from the arXiv v1 text; section names as in that version)

The example is adapted from the paper's prose; the Lean here is written for this repo and is not from the paper's library (AxQM).

- Postulate 1, in "Library design": "Each quantum system has a finite-dimensional complex Hilbert space, and its state is a density operator on that space, a positive operator of trace one. Pure states are unit vectors."
- Extended Data Table 1 ("Statements of Nielsen & Chuang that the system refuted or corrected"; see Methods, "Errors and ambiguities in the textbook"), Ex. 10.38 (p. 461 of Nielsen & Chuang): "Agreement on the conjugates of Z₁, Z₂, X₁, X₂ fixes U only up to a global phase (V = −U satisfies the hypothesis), so 'U = V' fails; true: U = e^{iθ}V" (classified there as Error (global phase); LaTeX rendered as plain text). Ex. 7.38 is a second global-phase entry.
- "Use cases", on the same concept-versus-representation theme: "a state of it is (ρ : State qubit), rather than an operator that carries its defining conditions as separate hypotheses", with a footnote showing the bare-matrix form `(ρ : EuclideanSpace ℂ (Fin 2) → L[ℂ] EuclideanSpace ℂ (Fin 2)) (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)`.
- Framing, in "Challenges in physics formalisation": a statement can "pass the machine verifier and still fail to capture the semantics of the concept it represents" (F1), and can "compile while carrying no trace of the physical interpretation assigned to its underlying mathematical objects" (F3).

The paper does not state this exact phase-invariance lemma. The lemma was chosen and written when this pair was added, built from the quoted passages.

## What the Lean file does and does not prove

Proved (no `sorry`):

- `pureDensity_phase_smul` (the paired declaration): `pureDensity (e^{iθ} • ψ) = pureDensity ψ`.
- `pureDensity_trace_one`: for `‖ψ‖ = 1`, `pureDensity ψ` has trace one.
- `neg_ne_self`: for `ψ ≠ 0`, `-ψ ≠ ψ`. The representation is not injective on states.

Not proved: anything about the paper's AxQM library, its `State` structure or grounding linters. `pureDensity` is a plain `Matrix (Fin 2) (Fin 2) ℂ` definition, so this file is ungrounded in the paper's sense. Nothing about mixed states, composite systems, or the unitary-up-to-phase statement of Ex. 10.38.

## Unfaithful variant (the negative)

| Declaration | Compiles and is proved | Says the claim |
|---|---|---|
| `QubitPhaseInvariance.pureDensity_phase_smul` | yes | **yes**: invariance of the state (the density operator) |
| `QubitPhaseInvariance.Unfaithful.norm_phase_smul` | yes | **no**: invariance of the vector's norm, a representation-level quantity |

`Unfaithful.norm_phase_smul : ‖e^{iθ} • ψ‖ = ‖ψ‖` is true and reads like "global phase does not matter". It is a statement about the representation (the vector), not about the state. It never mentions `pureDensity`, so it would hold unchanged if `pureDensity` were any function at all. A checker that only asks "does it build, does `#print axioms` look clean?" passes both. Telling them apart takes the prose claim and a reader (or reviewer) who asks which object the invariance is about.

## Scope

One example, one faithful declaration, one hand-built unfaithful variant. It is a seed for a test pair, not a result: it says nothing about how well any checker or reviewer separates faithful from unfaithful declarations in physics.
