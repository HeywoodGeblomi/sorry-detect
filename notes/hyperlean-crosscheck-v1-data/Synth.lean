/-! Synthetic probes for the HyperLean x sorry-detect cross-check (local only). -/
namespace Synth

/-- A custom (non-standard) axiom. -/
axiom myAx : 2 + 2 = 5

theorem ax_direct : 2 + 2 = 5 := myAx

theorem ax_depth1 : (2 + 2 = 5) ∧ True := ⟨ax_direct, trivial⟩

theorem ax_depth2 : True ∧ (2 + 2 = 5) := ⟨trivial, ax_depth1.1⟩

/-- Hidden sorry: the word never appears in the proof body. -/
macro "trust_me" : tactic => `(tactic| sorry)

theorem hidden_sorry : (1 : Nat) = 2 := by trust_me

theorem hidden_depth1 : (1 : Nat) = 2 ∧ True := ⟨hidden_sorry, trivial⟩

theorem nd : 10007 % 7 = 4 := by native_decide

/-- Clean control. -/
theorem clean_ctrl : 2 + 2 = 4 := by decide

/-- Name-shadow probe: the binder is called `ax_direct`, the tainted global is never used. -/
theorem shadow_ctrl (ax_direct : Nat) : ax_direct + 0 = ax_direct := Nat.add_zero ax_direct

end Synth
