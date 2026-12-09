import PiPrimes.Witnesses.Frac
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Machin bounds for `arctan`

Mathlib already proves John Machin's identity

`Real.four_mul_arctan_inv_5_sub_arctan_inv_239`:
`4 * arctan (5⁻¹) - arctan (239⁻¹) = π / 4`.

It also proves the infinite series `Real.hasSum_arctan`, but not a finite
remainder inequality. For `0 < x`,

* `n` even: the partial sum is strictly less than `arctan x`,
* `n` odd: the partial sum is strictly greater than `arctan x`.

The derivative of the remainder is `(-1)^n x^(2n) / (1 + x^2)`, read off the
geometric sum for `1 / (1 + x^2)`. Partial sums that the kernel compares
against the 38-digit window are computed by `altFrac` in `Frac.lean`.
-/

namespace PiPrimes.Witnesses

open Set Real

/-- `geomPartial n x = ∑_{k < n} (-1)^k x^(2k)`. -/
noncomputable def geomPartial : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, x => geomPartial k x + (-1 : ℝ) ^ k * x ^ (2 * k)

/-- Partial sum `∑_{k < n} (-1)^k x^(2k+1) / (2k+1)`. -/
noncomputable def altArctanSumR : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, x =>
      altArctanSumR k x + (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ↑(2 * k + 1)

@[simp] theorem geomPartial_zero (x : ℝ) : geomPartial 0 x = 0 := rfl

@[simp] theorem geomPartial_succ (k : ℕ) (x : ℝ) :
    geomPartial (k + 1) x = geomPartial k x + (-1 : ℝ) ^ k * x ^ (2 * k) := rfl

@[simp] theorem altArctanSumR_zero (x : ℝ) : altArctanSumR 0 x = 0 := rfl

@[simp] theorem altArctanSumR_succ (k : ℕ) (x : ℝ) :
    altArctanSumR (k + 1) x =
      altArctanSumR k x + (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ↑(2 * k + 1) := rfl

theorem altArctanSumR_at_zero (n : ℕ) : altArctanSumR n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [altArctanSumR_succ, ih, zero_pow (by omega : 2 * k + 1 ≠ 0), mul_zero, zero_div, add_zero]

theorem geomPartial_eq (n : ℕ) (x : ℝ) :
    geomPartial n x = (1 - (-1 : ℝ) ^ n * x ^ (2 * n)) / (1 + x ^ 2) := by
  have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 1 + x ^ 2 := by positivity
    exact this.ne'
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [geomPartial_succ, ih]
    field_simp [hden]
    ring

theorem continuous_altArctanSumR (n : ℕ) : Continuous (altArctanSumR n) := by
  induction n with
  | zero =>
    change Continuous (fun x => altArctanSumR 0 x)
    simp only [altArctanSumR_zero]
    exact continuous_const
  | succ k ih =>
    have heq : altArctanSumR (k + 1) =
        fun t => altArctanSumR k t + (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1) := by
      funext t; simp
    rw [heq]
    exact ih.add ((continuous_const.mul (continuous_id.pow (2 * k + 1))).div_const _)

theorem hasDerivAt_altArctanSumR (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => altArctanSumR n t) (geomPartial n x) x := by
  induction n generalizing x with
  | zero =>
    change HasDerivAt (fun t => altArctanSumR 0 t) (geomPartial 0 x) x
    simp only [altArctanSumR_zero, geomPartial_zero]
    exact hasDerivAt_const x 0
  | succ k ih =>
    have hc : (↑(2 * k + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k))
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1))
        ((↑(2 * k + 1) : ℝ) * x ^ (2 * k)) x := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * k + 1) x
    have hmul := hpow.const_mul (((-1 : ℝ) ^ k) / ↑(2 * k + 1))
    have hfun : (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ↑(2 * k + 1)) =
        fun t => (((-1 : ℝ) ^ k) / ↑(2 * k + 1)) * t ^ (2 * k + 1) := by
      funext t; ring
    have hder :
        ((-1 : ℝ) ^ k / ↑(2 * k + 1)) * (↑(2 * k + 1) * x ^ (2 * k)) =
          (-1 : ℝ) ^ k * x ^ (2 * k) := by
      field_simp [hc]
    have hterm : HasDerivAt (fun t => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ↑(2 * k + 1))
        ((-1 : ℝ) ^ k * x ^ (2 * k)) x := by
      rw [hfun]
      exact hmul.congr_deriv hder
    have heq : (fun t => altArctanSumR (k + 1) t) =
        (fun t => altArctanSumR k t) +
          fun t => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ↑(2 * k + 1) := by
      funext t
      simp [altArctanSumR_succ, Pi.add_apply]
    have hdg : geomPartial (k + 1) x =
        geomPartial k x + (-1 : ℝ) ^ k * x ^ (2 * k) := by
      simp [geomPartial_succ]
    rw [heq, hdg]
    exact (ih x).add hterm

theorem hasDerivAt_arctan_sub_alt (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => arctan t - altArctanSumR n t)
      ((-1 : ℝ) ^ n * x ^ (2 * n) / (1 + x ^ 2)) x := by
  have h := (hasDerivAt_arctan x).sub (hasDerivAt_altArctanSumR n x)
  apply h.congr_deriv
  rw [geomPartial_eq]
  have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 1 + x ^ 2 := by positivity
    exact this.ne'
  field_simp [hden]
  ring

theorem altArctanSumR_lt_arctan_of_even {n : ℕ} (hn : Even n) {x : ℝ} (hx : 0 < x) :
    altArctanSumR n x < arctan x := by
  let f : ℝ → ℝ := fun t => arctan t - altArctanSumR n t
  have hcont : ContinuousOn f (Icc 0 x) :=
    (continuous_arctan.sub (continuous_altArctanSumR n)).continuousOn
  have hderiv : ∀ t ∈ interior (Icc 0 x), 0 < deriv f t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have hhd := hasDerivAt_arctan_sub_alt n t
    rw [hhd.deriv, hn.neg_one_pow]
    positivity
  have hmono : StrictMonoOn f (Icc 0 x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont hderiv
  have hlt : f 0 < f x :=
    hmono (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  have h0 : f 0 = 0 := by simp [f, arctan_zero, altArctanSumR_at_zero]
  rw [h0] at hlt
  simpa [f] using hlt

theorem arctan_lt_altArctanSumR_of_odd {n : ℕ} (hn : Odd n) {x : ℝ} (hx : 0 < x) :
    arctan x < altArctanSumR n x := by
  let f : ℝ → ℝ := fun t => arctan t - altArctanSumR n t
  have hcont : ContinuousOn f (Icc 0 x) :=
    (continuous_arctan.sub (continuous_altArctanSumR n)).continuousOn
  have hderiv : ∀ t ∈ interior (Icc 0 x), deriv f t < 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have hhd := hasDerivAt_arctan_sub_alt n t
    rw [hhd.deriv, hn.neg_one_pow]
    have hpos : 0 < t ^ (2 * n) / (1 + t ^ 2) := by positivity
    have hrewrite :
        (-1 : ℝ) * t ^ (2 * n) / (1 + t ^ 2) = -(t ^ (2 * n) / (1 + t ^ 2)) := by ring
    rw [hrewrite]
    exact neg_lt_zero.mpr hpos
  have hanti : StrictAntiOn f (Icc 0 x) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 x) hcont hderiv
  have hlt : f x < f 0 :=
    hanti (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  have h0 : f 0 = 0 := by simp [f, arctan_zero, altArctanSumR_at_zero]
  rw [h0] at hlt
  simpa [f] using hlt

/-- Machin, rearranged: `π = 16 arctan(1/5) - 4 arctan(1/239)`. -/
theorem pi_eq_machin :
    π = 16 * arctan (5⁻¹) - 4 * arctan (239⁻¹) := by
  have h := four_mul_arctan_inv_5_sub_arctan_inv_239
  calc
    π = 4 * (π / 4) := by ring
    _ = 4 * (4 * arctan (5⁻¹) - arctan (239⁻¹)) := by rw [h]
    _ = 16 * arctan (5⁻¹) - 4 * arctan (239⁻¹) := by ring

/-! ## Relating `Frac` to `ℝ` -/

noncomputable def Frac.toReal (a : Frac) : ℝ := (a.num : ℝ) / (a.den : ℝ)

theorem Frac.toReal_norm (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (Frac.norm n d).toReal = (n : ℝ) / (d : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne'
  simp only [Frac.norm, hd0, ite_false, Frac.toReal]
  set g := Int.gcd n (d : ℤ) with hg
  have hgpos : 0 < g := by
    rw [hg, Int.gcd]
    exact Nat.gcd_pos_of_pos_right n.natAbs (by simpa using hd)
  have hgn : (g : ℤ) ∣ n := by simpa [hg] using Int.gcd_dvd_left n (d : ℤ)
  have hgdZ : (g : ℤ) ∣ (d : ℤ) := by simpa [hg] using Int.gcd_dvd_right n (d : ℤ)
  have hgd : g ∣ d := (Int.natCast_dvd_natCast).mp hgdZ
  have hnum : ((Int.ediv n (g : ℤ)) : ℝ) * (g : ℝ) = (n : ℝ) := by
    have hmul : Int.ediv n (g : ℤ) * (g : ℤ) = n := Int.ediv_mul_cancel hgn
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hmul
    simpa [Int.cast_mul, Int.cast_natCast] using hcast
  have hden : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by
    have hmul : d / g * g = d := Nat.div_mul_cancel hgd
    exact congrArg (fun z : ℕ => (z : ℝ)) hmul ▸ (Nat.cast_mul (d / g) g).symm
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hdenpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hden' : (0 : ℝ) < (d / g : ℕ) := by
    have : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hgd) hgpos
    exact_mod_cast this
  rw [div_eq_div_iff (by exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hd hgd) hgpos).ne') hdenpos.ne']
  have hed : ((Int.ediv n (g : ℤ)) : ℝ) * (d : ℝ) =
      ((Int.ediv n (g : ℤ)) : ℝ) * (((d / g : ℕ) : ℝ) * (g : ℝ)) := by
    rw [← hden]
  have hcomm : ((Int.ediv n (g : ℤ)) : ℝ) * (((d / g : ℕ) : ℝ) * (g : ℝ)) =
      ((Int.ediv n (g : ℤ)) : ℝ) * ((g : ℝ) * ((d / g : ℕ) : ℝ)) := by
    rw [mul_comm ((d / g : ℕ) : ℝ) (g : ℝ)]
  have hassoc : ((Int.ediv n (g : ℤ)) : ℝ) * ((g : ℝ) * ((d / g : ℕ) : ℝ)) =
      (((Int.ediv n (g : ℤ)) : ℝ) * (g : ℝ)) * ((d / g : ℕ) : ℝ) := by
    rw [← mul_assoc]
  have hcancel : (((Int.ediv n (g : ℤ)) : ℝ) * (g : ℝ)) * ((d / g : ℕ) : ℝ) =
      (n : ℝ) * ((d / g : ℕ) : ℝ) := by
    rw [hnum]
  exact hed.trans <| hcomm.trans <| hassoc.trans hcancel

theorem Frac.den_pos_norm {n : ℤ} {d : ℕ} (hd : 0 < d) : 0 < (Frac.norm n d).den := by
  have hd0 : d ≠ 0 := hd.ne'
  simp only [Frac.norm, hd0, ite_false]
  set g := Int.gcd n (d : ℤ)
  have hgpos : 0 < g := by
    change 0 < n.natAbs.gcd (d : ℤ).natAbs
    simpa using Nat.gcd_pos_of_pos_right n.natAbs hd
  have hgd : g ∣ d := (Int.natCast_dvd_natCast).mp (Int.gcd_dvd_right n (d : ℤ))
  exact Nat.div_pos (Nat.le_of_dvd hd hgd) hgpos

theorem Frac.toReal_add (a b : Frac) (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.add b).toReal = a.toReal + b.toReal := by
  have hden : 0 < a.den * b.den := Nat.mul_pos ha hb
  rw [Frac.add, Frac.toReal_norm _ _ hden]
  simp only [Frac.toReal]
  have ha0 : (a.den : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [ha0, hb0]
  push_cast
  ring

theorem Frac.toReal_mul (a b : Frac) (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.mul b).toReal = a.toReal * b.toReal := by
  have hden : 0 < a.den * b.den := Nat.mul_pos ha hb
  rw [Frac.mul, Frac.toReal_norm _ _ hden]
  simp only [Frac.toReal]
  have ha0 : (a.den : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [ha0, hb0]
  push_cast
  ring

theorem Frac.toReal_neg (a : Frac) : a.neg.toReal = -a.toReal := by
  simp [Frac.neg, Frac.toReal, neg_div]

theorem Frac.toReal_nsmul (k : ℕ) (a : Frac) (ha : 0 < a.den) :
    (a.nsmul k).toReal = (k : ℝ) * a.toReal := by
  rw [Frac.nsmul, Frac.toReal_norm _ _ ha, Frac.toReal]
  simp [Nat.cast_mul, mul_div_assoc]

theorem Frac.toReal_pow (a : Frac) (n : ℕ) (ha : 0 < a.den) :
    (a.pow n).toReal = a.toReal ^ n := by
  induction n with
  | zero =>
    simp [Frac.pow, Frac.one, Frac.toReal]
  | succ n ih =>
    have hden : 0 < (a.pow n).den := by
      -- den positivity of pow, proved inline by a second induction would be heavy;
      -- `pow` only multiplies, and `one` has den 1. Track it here.
      clear ih
      induction n with
      | zero => simp [Frac.pow, Frac.one]
      | succ n ihn =>
        rw [Frac.pow]
        exact Frac.den_pos_norm (Nat.mul_pos ihn ha)
    rw [Frac.pow, Frac.toReal_mul _ _ hden ha, ih, pow_succ, mul_comm]

theorem Frac.den_pos_pow (a : Frac) (n : ℕ) (ha : 0 < a.den) : 0 < (a.pow n).den := by
  induction n with
  | zero => simp [Frac.pow, Frac.one]
  | succ n ih =>
    rw [Frac.pow]
    exact Frac.den_pos_norm (Nat.mul_pos ih ha)

theorem Frac.den_pos_neg (a : Frac) (ha : 0 < a.den) : 0 < a.neg.den := by
  simpa [Frac.neg] using ha

theorem termFrac_toReal (i : ℕ) (x : Frac) (hx : 0 < x.den) :
    (termFrac i x).toReal =
      (-1 : ℝ) ^ i * x.toReal ^ (2 * i + 1) / (2 * i + 1) := by
  have hpowden : 0 < (x.pow (2 * i + 1)).den := Frac.den_pos_pow x _ hx
  have hdiv : 0 < (2 * i + 1) := by omega
  have hnorm : 0 < (Frac.norm 1 (2 * i + 1)).den := Frac.den_pos_norm hdiv
  unfold termFrac
  by_cases hi : i % 2 = 0
  · have he : Even i := by
      rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
      exact hi
    simp only [hi, ite_true]
    rw [Frac.toReal_mul _ _ hpowden hnorm, Frac.toReal_pow _ _ hx,
      Frac.toReal_norm _ _ hdiv, he.neg_one_pow]
    simp [div_eq_mul_inv, mul_assoc, one_div]
  · have ho : Odd i := by
      rw [Nat.odd_iff]
      omega
    simp only [hi, ite_false]
    have hnegden : 0 < (x.pow (2 * i + 1)).neg.den := Frac.den_pos_neg _ hpowden
    rw [Frac.toReal_mul _ _ hnegden hnorm, Frac.toReal_neg, Frac.toReal_pow _ _ hx,
      Frac.toReal_norm _ _ hdiv, ho.neg_one_pow]
    simp [div_eq_mul_inv, mul_assoc, one_div, neg_mul, neg_div]

theorem altFrac_den_pos (n : ℕ) (x : Frac) (hx : 0 < x.den) : 0 < (altFrac n x).den := by
  induction n with
  | zero => simp [altFrac, Frac.zero]
  | succ k ih =>
    rw [altFrac]
    have ht : 0 < (termFrac k x).den := by
      unfold termFrac
      have hpowden : 0 < (x.pow (2 * k + 1)).den := Frac.den_pos_pow x _ hx
      have hdiv : 0 < 2 * k + 1 := by omega
      have hnorm : 0 < (Frac.norm 1 (2 * k + 1)).den := Frac.den_pos_norm hdiv
      by_cases hk : k % 2 = 0
      · simp only [hk, ite_true]
        exact Frac.den_pos_norm (Nat.mul_pos hpowden hnorm)
      · simp only [hk, ite_false]
        exact Frac.den_pos_norm (Nat.mul_pos (Frac.den_pos_neg _ hpowden) hnorm)
    exact Frac.den_pos_norm (Nat.mul_pos ih ht)

theorem altFrac_toReal (n : ℕ) (x : Frac) (hx : 0 < x.den) :
    (altFrac n x).toReal = altArctanSumR n x.toReal := by
  induction n with
  | zero =>
    simp [altFrac, Frac.zero, Frac.toReal, altArctanSumR_zero]
  | succ k ih =>
    have htermden : 0 < (termFrac k x).den := by
      unfold termFrac
      have hpowden : 0 < (x.pow (2 * k + 1)).den := Frac.den_pos_pow x _ hx
      have hdiv : 0 < 2 * k + 1 := by omega
      have hnorm : 0 < (Frac.norm 1 (2 * k + 1)).den := Frac.den_pos_norm hdiv
      by_cases hk : k % 2 = 0
      · simp only [hk, ite_true]
        exact Frac.den_pos_norm (Nat.mul_pos hpowden hnorm)
      · simp only [hk, ite_false]
        exact Frac.den_pos_norm (Nat.mul_pos (Frac.den_pos_neg _ hpowden) hnorm)
    rw [altFrac, altArctanSumR_succ, Frac.toReal_add _ _ (altFrac_den_pos k x hx) htermden,
      ih, termFrac_toReal k x hx]
    have hdenR : (2 * (k : ℝ) + 1) = (↑(2 * k + 1) : ℝ) := by norm_cast
    rw [hdenR]

theorem Frac.blt_iff {a b : Frac} (ha : 0 < a.den) (hb : 0 < b.den) :
    a.blt b = true ↔ a.toReal < b.toReal := by
  simp only [Frac.blt, Frac.toReal, decide_eq_true_eq]
  have ha0 : (0 : ℝ) < a.den := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b.den := by exact_mod_cast hb
  rw [div_lt_div_iff₀ ha0 hb0]
  norm_cast

end PiPrimes.Witnesses
