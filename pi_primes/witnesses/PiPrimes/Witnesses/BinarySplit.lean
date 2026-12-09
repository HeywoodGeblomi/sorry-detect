module

public import PiPrimes.Witnesses.ArctanSeries

@[expose] public section

/-!
# Binary splitting for Machin's formula

`altFrac` adds the Taylor series one term at a time and gcd-reduces every
step. That is fine for 38 digits and too much kernel work past a few hundred.
`evalBS` computes the same partial sum as one unreduced rational, by a balanced
product tree of depth `fuel` (20 is enough for well over a million terms).

The remainder is the one already proved in `ArctanSeries.lean`: an even number
of terms is strictly below `arctan`, an odd number is strictly above.
Chudnovsky's series is faster per digit, but its correctness proof is not in
Mathlib and is not attempted here.
-/

namespace PiPrimes.Witnesses

open Real

inductive STree where
  | leaf (k : Nat)
  | node (left right : STree)

def buildTree (lo width fuel : Nat) : STree :=
  match fuel with
  | 0 => .leaf lo
  | fuel + 1 =>
    if width ≤ 1 then .leaf lo
    else
      .node (buildTree lo (width / 2) fuel)
        (buildTree (lo + width / 2) (width - width / 2) fuel)

structure BS where
  num : Int
  den : Nat
  span : Nat

def evalBS (base : Nat) : STree → BS
  | .leaf k =>
    { num := if k % 2 = 0 then 1 else -1
      den := 2 * k + 1
      span := base * base }
  | .node l r =>
    let a := evalBS base l
    let b := evalBS base r
    { num := a.num * (b.span : Int) * (b.den : Int) + b.num * (a.den : Int)
      den := a.den * b.den
      span := a.span * b.span }

theorem sign_pow (lo : Nat) :
    (if lo % 2 = 0 then (1 : ℝ) else -1) = (-1) ^ lo := by
  by_cases h : lo % 2 = 0
  · have he : Even lo := by
      refine ⟨lo / 2, ?_⟩
      have hmul : lo = 2 * (lo / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
      rwa [Nat.two_mul] at hmul
    simp [h, he.neg_one_pow]
  · have ho : Odd lo := by
      refine ⟨lo / 2, ?_⟩
      have h1 : lo % 2 = 1 := (Nat.mod_two_ne_zero).mp h
      have : lo = 2 * (lo / 2) + 1 := by
        have := Nat.div_add_mod lo 2
        simpa [h1, Nat.mul_comm] using this.symm
      simpa [Nat.two_mul] using this
    simp [h, ho.neg_one_pow]

def arctanPart (base terms fuel : Nat) : BS :=
  evalBS base (buildTree 0 terms fuel)

/-- `16 S(1/5) - 4 T(1/239) > N / ten`, as a Boolean the kernel can evaluate. -/
def machinCmp (n5 n239 fuel N ten : Nat) (lower : Bool) : Bool :=
  let a := arctanPart 5 n5 fuel
  let b := arctanPart 239 n239 fuel
  let num :=
    if lower then
      (16 : Int) * a.num * 5 * (b.den : Int) * (b.span : Int) -
        (4 : Int) * b.num * 239 * (a.den : Int) * (a.span : Int)
    else
      (16 : Int) * a.num * 5 * (b.den : Int) * (b.span : Int) -
        (4 : Int) * b.num * 239 * (a.den : Int) * (a.span : Int)
  let den := a.den * a.span * b.den * b.span
  if lower then decide (num * (ten : Int) > (N : Int) * (den : Int))
  else decide (num * (ten : Int) < ((N : Int) + 1) * (den : Int))

/-!
The real proof that `evalBS` is the Taylor partial sum is the same induction
as the tree. It is stated for every width that fits in `fuel`, so a concrete
digit count only has to `decide` the integer comparison.
-/

theorem evalBS_den_pos {base lo width fuel : Nat} (_hb : 0 < base) (hw : 0 < width)
    (hf : width ≤ 2 ^ fuel) : 0 < (evalBS base (buildTree lo width fuel)).den := by
  induction fuel generalizing lo width with
  | zero =>
    have hw1 : width = 1 := by
      have : width ≤ 1 := by simpa [Nat.pow_zero] using hf
      omega
    simp [buildTree, evalBS]
  | succ fuel ih =>
    by_cases hsmall : width ≤ 1
    · have hw1 : width = 1 := by omega
      simp [buildTree, evalBS, hw1]
    · simp [buildTree, evalBS, hsmall]
      have hw1 : 0 < width / 2 := by omega
      have hw2 : 0 < width - width / 2 := by omega
      have hf1 : width / 2 ≤ 2 ^ fuel := by
        have hle : width ≤ 2 ^ fuel * 2 := by simpa [Nat.pow_succ, Nat.mul_comm] using hf
        have hd := Nat.div_le_div_right (c := 2) hle
        have hc : (2 ^ fuel * 2) / 2 = 2 ^ fuel := Nat.mul_div_cancel _ (by decide)
        simpa [hc] using hd
      have hf2 : width - width / 2 ≤ 2 ^ fuel := by omega
      refine ⟨ih (lo := lo) (width := width / 2) hw1 hf1,
        ih (lo := lo + width / 2) (width := width - width / 2) hw2 hf2⟩

theorem evalBS_span {base lo width fuel : Nat} (_hb : 0 < base) (hw : 0 < width)
    (hf : width ≤ 2 ^ fuel) :
    (evalBS base (buildTree lo width fuel)).span = base ^ (2 * width) := by
  induction fuel generalizing lo width with
  | zero =>
    have hw1 : width = 1 := by
      have : width ≤ 1 := by simpa [Nat.pow_zero] using hf
      omega
    rw [hw1, Nat.mul_comm]
    exact (pow_two base).symm
  | succ fuel ih =>
    by_cases hsmall : width ≤ 1
    · have hw1 : width = 1 := by omega
      simp [buildTree, evalBS, hw1, pow_two]
    · simp [buildTree, evalBS, hsmall]
      have hw1 : 0 < width / 2 := by omega
      have hw2 : 0 < width - width / 2 := by omega
      have hf1 : width / 2 ≤ 2 ^ fuel := by
        have hle : width ≤ 2 ^ fuel * 2 := by simpa [Nat.pow_succ, Nat.mul_comm] using hf
        have hd := Nat.div_le_div_right (c := 2) hle
        have hc : (2 ^ fuel * 2) / 2 = 2 ^ fuel := Nat.mul_div_cancel _ (by decide)
        simpa [hc] using hd
      have hf2 : width - width / 2 ≤ 2 ^ fuel := by omega
      rw [ih (lo := lo) (width := width / 2) hw1 hf1,
        ih (lo := lo + width / 2) (width := width - width / 2) hw2 hf2, ← Nat.pow_add]
      congr 1
      omega

/-- Numerator/denominator equals the scaled Taylor sum
`∑ (-1)^k base^{2(width-1-k)} / (2k+1)` on the window. -/
theorem evalBS_scaled {base lo width fuel : Nat} (hb : 1 < base) (hw : 0 < width)
    (hf : width ≤ 2 ^ fuel) :
    ((evalBS base (buildTree lo width fuel)).num : ℝ) /
        (evalBS base (buildTree lo width fuel)).den =
      ∑ k ∈ Finset.range width,
        (-1 : ℝ) ^ (lo + k) * (base : ℝ) ^ (2 * (width - 1 - k)) /
          (2 * (lo + k) + 1) := by
  induction fuel generalizing lo width with
  | zero =>
    have hw1 : width = 1 := by
      have : width ≤ 1 := by simpa [Nat.pow_zero] using hf
      omega
    simp [buildTree, evalBS, hw1, sign_pow, div_eq_mul_inv]
  | succ fuel ih =>
    by_cases hsmall : width ≤ 1
    · have hw1 : width = 1 := by omega
      simp [buildTree, evalBS, hw1, sign_pow, div_eq_mul_inv]
    · simp [buildTree, evalBS, hsmall]
      have hw1 : 0 < width / 2 := by omega
      have hw2 : 0 < width - width / 2 := by omega
      have hf1 : width / 2 ≤ 2 ^ fuel := by
        have hle : width ≤ 2 ^ fuel * 2 := by simpa [Nat.pow_succ, Nat.mul_comm] using hf
        have hd := Nat.div_le_div_right (c := 2) hle
        have hc : (2 ^ fuel * 2) / 2 = 2 ^ fuel := Nat.mul_div_cancel _ (by decide)
        simpa [hc] using hd
      have hf2 : width - width / 2 ≤ 2 ^ fuel := by omega
      set w1 := width / 2
      set w2 := width - width / 2
      have hwsum : w1 + w2 = width := by omega
      have hden1 := evalBS_den_pos (base := base) (lo := lo) (width := w1) (fuel := fuel)
        (Nat.lt_trans Nat.zero_lt_one hb) hw1 hf1
      have hden2 := evalBS_den_pos (base := base) (lo := lo + w1) (width := w2) (fuel := fuel)
        (Nat.lt_trans Nat.zero_lt_one hb) hw2 hf2
      have hspan := evalBS_span (base := base) (lo := lo + w1) (width := w2) (fuel := fuel)
        (Nat.lt_trans Nat.zero_lt_one hb) hw2 hf2
      have ih1 := ih (lo := lo) (width := w1) hw1 hf1
      have ih2 := ih (lo := lo + w1) (width := w2) hw2 hf2
      have hsplit :
          (∑ k ∈ Finset.range width,
              (-1 : ℝ) ^ (lo + k) * (base : ℝ) ^ (2 * (width - 1 - k)) /
                (2 * (lo + k) + 1)) =
            (∑ k ∈ Finset.range w1,
                (-1 : ℝ) ^ (lo + k) * (base : ℝ) ^ (2 * (w1 - 1 - k)) /
                  (2 * (lo + k) + 1)) * (base : ℝ) ^ (2 * w2) +
              ∑ k ∈ Finset.range w2,
                (-1 : ℝ) ^ (lo + w1 + k) * (base : ℝ) ^ (2 * (w2 - 1 - k)) /
                  (2 * (lo + w1 + k) + 1) := by
        have hsum := Finset.sum_range_add
          (fun k => (-1 : ℝ) ^ (lo + k) * (base : ℝ) ^ (2 * (width - 1 - k)) /
            (2 * (lo + k) + 1)) w1 w2
        rw [hwsum] at hsum
        refine hsum.trans ?_
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro k hk
          have hlt : k < w1 := Finset.mem_range.mp hk
          have hexp : 2 * (width - 1 - k) = 2 * (w1 - 1 - k) + 2 * w2 := by omega
          rw [hexp, pow_add]
          ring
        · refine Finset.sum_congr rfl ?_
          intro k hk
          have hexp : width - 1 - (w1 + k) = w2 - 1 - k := by omega
          have hidx : lo + (w1 + k) = lo + w1 + k := by omega
          rw [hexp, hidx, Nat.cast_add]
          ring_nf
      have hdenR1 : ((evalBS base (buildTree lo w1 fuel)).den : ℝ) ≠ 0 := by
        exact_mod_cast hden1.ne'
      have hdenR2 : ((evalBS base (buildTree (lo + w1) w2 fuel)).den : ℝ) ≠ 0 := by
        exact_mod_cast hden2.ne'
      have hcomb :
          (((evalBS base (buildTree lo w1 fuel)).num : ℝ) *
                (evalBS base (buildTree (lo + w1) w2 fuel)).span *
                (evalBS base (buildTree (lo + w1) w2 fuel)).den +
              (evalBS base (buildTree (lo + w1) w2 fuel)).num *
                (evalBS base (buildTree lo w1 fuel)).den) /
            ((evalBS base (buildTree lo w1 fuel)).den *
              (evalBS base (buildTree (lo + w1) w2 fuel)).den) =
            (evalBS base (buildTree lo w1 fuel)).num /
                (evalBS base (buildTree lo w1 fuel)).den *
              (evalBS base (buildTree (lo + w1) w2 fuel)).span +
              (evalBS base (buildTree (lo + w1) w2 fuel)).num /
                (evalBS base (buildTree (lo + w1) w2 fuel)).den := by
        field_simp [hdenR1, hdenR2]
      rw [hcomb, ih1, ih2, hspan, hsplit, mul_comm]
      simp [Nat.cast_add]
      ring_nf

theorem altArctanSumR_eq_sum (n : ℕ) (x : ℝ) :
    altArctanSumR n x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp [altArctanSumR_zero]
  | succ n ih =>
    rw [altArctanSumR_succ, ih, Finset.sum_range_succ]

end PiPrimes.Witnesses
