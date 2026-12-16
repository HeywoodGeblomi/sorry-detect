/-
Verdict reducer for one sorry-detect evidence record.

Twelve gates, each `accept`, `reject`, `inconclusive`, or `missing`.
`reject` on any gate dominates: the verdict is `reject` even when another
gate is `inconclusive` or `missing`. `pass` is every gate `accept`.
Anything else is `inconclusive`, so a missing or mismatched gate is not `pass`.

Proofs are by cases on `Bool`.
-/

namespace SorryDetect

inductive Outcome where
  | accept
  | reject
  | inconclusive
  | missing
  deriving DecidableEq, Repr, Inhabited

inductive Verdict where
  | pass
  | reject
  | inconclusive
  deriving DecidableEq, Repr, Inhabited

/-- The seven quorum kernels, then C4, C6, C7, the olean bind, and the sandbox. -/
structure Gates where
  leanKernel : Outcome
  leancheckerParanoid : Outcome
  lean4lean : Outcome
  nanoda : Outcome
  conLeche : Outcome
  conRon : Outcome
  indModels : Outcome
  c4 : Outcome
  c6 : Outcome
  c7 : Outcome
  buildState : Outcome
  sandbox : Outcome
  deriving DecidableEq, Repr, Inhabited

def anyReject (g : Gates) : Bool :=
  g.leanKernel == .reject || g.leancheckerParanoid == .reject || g.lean4lean == .reject ||
    g.nanoda == .reject || g.conLeche == .reject || g.conRon == .reject ||
    g.indModels == .reject || g.c4 == .reject || g.c6 == .reject || g.c7 == .reject ||
    g.buildState == .reject || g.sandbox == .reject

def allAccept (g : Gates) : Bool :=
  g.leanKernel == .accept && g.leancheckerParanoid == .accept && g.lean4lean == .accept &&
    g.nanoda == .accept && g.conLeche == .accept && g.conRon == .accept &&
    g.indModels == .accept && g.c4 == .accept && g.c6 == .accept && g.c7 == .accept &&
    g.buildState == .accept && g.sandbox == .accept

def decide (g : Gates) : Verdict :=
  if anyReject g then .reject
  else if allAccept g then .pass
  else .inconclusive

theorem reject_dominates (g : Gates) (h : anyReject g = true) : decide g = .reject := by
  simp [decide, h]

/-- A kernel `reject` together with an `inconclusive` kernel is still `reject`. -/
theorem reject_dominates_inconclusive (g : Gates)
    (hReject : g.leanKernel = .reject) (hInc : g.nanoda = .inconclusive) :
    decide g = .reject ∧ g.nanoda = .inconclusive := by
  refine ⟨?_, hInc⟩
  apply reject_dominates
  simp [anyReject, hReject]

theorem pass_iff (g : Gates) :
    decide g = .pass ↔ allAccept g = true ∧ anyReject g = false := by
  cases hr : anyReject g <;> cases ha : allAccept g <;> simp [decide, hr, ha]

theorem pass_all_accept (g : Gates) (h : decide g = .pass) : allAccept g = true :=
  (pass_iff g).mp h |>.1

theorem pass_not_reject (g : Gates) (h : decide g = .pass) : anyReject g = false :=
  (pass_iff g).mp h |>.2

theorem pass_lean_kernel (g : Gates) (h : decide g = .pass) : g.leanKernel = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.leanKernel <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_leanchecker_paranoid (g : Gates) (h : decide g = .pass) :
    g.leancheckerParanoid = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.leancheckerParanoid <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_lean4lean (g : Gates) (h : decide g = .pass) : g.lean4lean = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.lean4lean <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_nanoda (g : Gates) (h : decide g = .pass) : g.nanoda = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.nanoda <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_con_leche (g : Gates) (h : decide g = .pass) : g.conLeche = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.conLeche <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_con_ron (g : Gates) (h : decide g = .pass) : g.conRon = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.conRon <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_ind_models (g : Gates) (h : decide g = .pass) : g.indModels = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.indModels <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_c4_gate (g : Gates) (h : decide g = .pass) : g.c4 = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.c4 <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_c6_gate (g : Gates) (h : decide g = .pass) : g.c6 = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.c6 <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_c7_gate (g : Gates) (h : decide g = .pass) : g.c7 = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.c7 <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_build_gate (g : Gates) (h : decide g = .pass) : g.buildState = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.buildState <;> simp [allAccept, hk] at hAll <;> rfl

theorem pass_sandbox_gate (g : Gates) (h : decide g = .pass) : g.sandbox = .accept := by
  have hAll := pass_all_accept g h
  cases hk : g.sandbox <;> simp [allAccept, hk] at hAll <;> rfl

theorem not_accept_not_pass (g : Gates) (h : allAccept g = false) : decide g ≠ .pass := by
  intro hp
  have := pass_all_accept g hp
  rw [h] at this
  exact Bool.noConfusion this

/-- A standard Lean axiom name. Nothing else is inside the closure. -/
def axiomAllowed (name : String) : Bool :=
  name == "propext" || name == "Classical.choice" || name == "Quot.sound"

def axiomsOk (names : List String) : Bool :=
  names.all axiomAllowed

structure Evidence where
  leanKernel : Outcome
  leancheckerParanoid : Outcome
  lean4lean : Outcome
  nanoda : Outcome
  conLeche : Outcome
  conRon : Outcome
  indModels : Outcome
  c4Pass : Bool
  c4Seen : Bool
  axioms : List String
  specDigest : String
  specExpected : String
  c7Findings : Nat
  c7Seen : Bool
  oleanDigest : String
  oleanAfter : String
  sandboxOn : Bool
  sandboxSeen : Bool
  deriving Repr

def c4Outcome (e : Evidence) : Outcome :=
  if e.c4Seen = false then .missing
  else if e.c4Pass = true && axiomsOk e.axioms = true then .accept
  else .inconclusive

def c6Outcome (e : Evidence) : Outcome :=
  if e.specDigest == "" || e.specExpected == "" then .missing
  else if e.specDigest == e.specExpected then .accept
  else .inconclusive

def c7Outcome (e : Evidence) : Outcome :=
  if e.c7Seen == false then .missing
  else if e.c7Findings == 0 then .accept
  else .inconclusive

def buildOutcome (e : Evidence) : Outcome :=
  if e.oleanDigest == "" || e.oleanAfter == "" then .missing
  else if e.oleanDigest == e.oleanAfter then .accept
  else .inconclusive

def sandboxOutcome (e : Evidence) : Outcome :=
  if e.sandboxSeen = false then .missing
  else if e.sandboxOn = true then .accept
  else .inconclusive

def Evidence.toGates (e : Evidence) : Gates where
  leanKernel := e.leanKernel
  leancheckerParanoid := e.leancheckerParanoid
  lean4lean := e.lean4lean
  nanoda := e.nanoda
  conLeche := e.conLeche
  conRon := e.conRon
  indModels := e.indModels
  c4 := c4Outcome e
  c6 := c6Outcome e
  c7 := c7Outcome e
  buildState := buildOutcome e
  sandbox := sandboxOutcome e

def decideEvidence (e : Evidence) : Verdict :=
  decide e.toGates

theorem c4_accept_structured (e : Evidence) (h : c4Outcome e = .accept) :
    e.c4Pass = true ∧ e.c4Seen = true ∧ axiomsOk e.axioms = true := by
  cases hs : e.c4Seen
  · simp [c4Outcome, hs] at h
  · cases hp : e.c4Pass
    · simp [c4Outcome, hs, hp] at h
    · cases ha : axiomsOk e.axioms
      · simp [c4Outcome, hs, hp, ha] at h
      · exact ⟨rfl, rfl, rfl⟩

theorem c6_accept_structured (e : Evidence) (h : c6Outcome e = .accept) :
    (e.specDigest == "") = false ∧ (e.specExpected == "") = false ∧
      (e.specDigest == e.specExpected) = true := by
  cases hd : e.specDigest == ""
  · cases he : e.specExpected == ""
    · cases hq : e.specDigest == e.specExpected
      · simp [c6Outcome, hd, he, hq] at h
      · exact ⟨rfl, rfl, rfl⟩
    · simp [c6Outcome, hd, he] at h
  · simp [c6Outcome, hd] at h

theorem c7_accept_structured (e : Evidence) (h : c7Outcome e = .accept) :
    e.c7Seen = true ∧ (e.c7Findings == 0) = true := by
  cases hs : e.c7Seen
  · simp [c7Outcome, hs] at h
  · cases hf : e.c7Findings == 0
    · simp [c7Outcome, hs, hf] at h
    · exact ⟨rfl, rfl⟩

theorem build_accept_structured (e : Evidence) (h : buildOutcome e = .accept) :
    (e.oleanDigest == "") = false ∧ (e.oleanAfter == "") = false ∧
      (e.oleanDigest == e.oleanAfter) = true := by
  cases hd : e.oleanDigest == ""
  · cases he : e.oleanAfter == ""
    · cases hq : e.oleanDigest == e.oleanAfter
      · simp [buildOutcome, hd, he, hq] at h
      · exact ⟨rfl, rfl, rfl⟩
    · simp [buildOutcome, hd, he] at h
  · simp [buildOutcome, hd] at h

theorem sandbox_accept_structured (e : Evidence) (h : sandboxOutcome e = .accept) :
    e.sandboxSeen = true ∧ e.sandboxOn = true := by
  cases hs : e.sandboxSeen
  · simp [sandboxOutcome, hs] at h
  · cases ho : e.sandboxOn
    · simp [sandboxOutcome, hs, ho] at h
    · exact ⟨rfl, rfl⟩

theorem pass_implies_c4 (e : Evidence) (h : decideEvidence e = .pass) :
    e.c4Pass = true ∧ axiomsOk e.axioms = true := by
  have hg : (Evidence.toGates e).c4 = .accept := pass_c4_gate (Evidence.toGates e) h
  have hgate : c4Outcome e = .accept := by simpa [Evidence.toGates] using hg
  have structured := c4_accept_structured e hgate
  exact ⟨structured.1, structured.2.2⟩

theorem pass_implies_spec (e : Evidence) (h : decideEvidence e = .pass) :
    (e.specDigest == "") = false ∧ (e.specDigest == e.specExpected) = true := by
  have hg : (Evidence.toGates e).c6 = .accept := pass_c6_gate (Evidence.toGates e) h
  have hgate : c6Outcome e = .accept := by simpa [Evidence.toGates] using hg
  have structured := c6_accept_structured e hgate
  exact ⟨structured.1, structured.2.2⟩

theorem pass_implies_c7 (e : Evidence) (h : decideEvidence e = .pass) :
    (e.c7Findings == 0) = true := by
  have hg : (Evidence.toGates e).c7 = .accept := pass_c7_gate (Evidence.toGates e) h
  have hgate : c7Outcome e = .accept := by simpa [Evidence.toGates] using hg
  exact (c7_accept_structured e hgate).2

theorem pass_implies_build (e : Evidence) (h : decideEvidence e = .pass) :
    (e.oleanDigest == "") = false ∧ (e.oleanDigest == e.oleanAfter) = true := by
  have hg : (Evidence.toGates e).buildState = .accept := pass_build_gate (Evidence.toGates e) h
  have hgate : buildOutcome e = .accept := by simpa [Evidence.toGates] using hg
  have structured := build_accept_structured e hgate
  exact ⟨structured.1, structured.2.2⟩

theorem pass_implies_sandbox (e : Evidence) (h : decideEvidence e = .pass) :
    e.sandboxOn = true := by
  have hg : (Evidence.toGates e).sandbox = .accept := pass_sandbox_gate (Evidence.toGates e) h
  have hgate : sandboxOutcome e = .accept := by simpa [Evidence.toGates] using hg
  exact (sandbox_accept_structured e hgate).2

theorem kernel_reject_is_reject (e : Evidence) (h : e.leanKernel = .reject) :
    decideEvidence e = .reject := by
  apply reject_dominates
  simp [Evidence.toGates, anyReject, h]

theorem missing_sandbox_not_pass (e : Evidence) (h : e.sandboxSeen = false) :
    decideEvidence e ≠ .pass := by
  intro hp
  have hs : e.sandboxSeen = true :=
    (sandbox_accept_structured e (by
      have hg : e.toGates.sandbox = .accept := pass_sandbox_gate e.toGates hp
      simpa [Evidence.toGates] using hg)).1
  exact Bool.noConfusion (h ▸ hs)

#print axioms reject_dominates
#print axioms reject_dominates_inconclusive
#print axioms pass_iff
#print axioms pass_lean_kernel
#print axioms pass_leanchecker_paranoid
#print axioms pass_lean4lean
#print axioms pass_nanoda
#print axioms pass_con_leche
#print axioms pass_con_ron
#print axioms pass_ind_models
#print axioms pass_c4_gate
#print axioms pass_c6_gate
#print axioms pass_c7_gate
#print axioms pass_build_gate
#print axioms pass_sandbox_gate
#print axioms pass_implies_c4
#print axioms pass_implies_spec
#print axioms pass_implies_c7
#print axioms pass_implies_build
#print axioms pass_implies_sandbox
#print axioms kernel_reject_is_reject
#print axioms missing_sandbox_not_pass

end SorryDetect
