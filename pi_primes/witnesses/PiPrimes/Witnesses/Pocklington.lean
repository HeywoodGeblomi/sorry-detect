module

public import PiPrimes.Witnesses.ModExp
public import Mathlib.Data.Nat.ModEq
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pocklington's criterion

If `n - 1 = f * r` with `f` prime and `n ≤ f * f`, and some base `a` satisfies
`a ^ (n - 1) ≡ 1 (mod n)` and `gcd(a ^ r - 1, n) = 1`, then every prime
divisor of `n` is `1 (mod f)`, hence `n` is prime.

This is the square-root case of Brillhart–Lehmer–Selfridge (their Corollary 1
to Theorem 4). Two stronger tests are not formalized:

* BLS Theorem 5, which allows a factored part only larger than `(n / 2) ^ (1 / 3)`
  after a square-discriminant side condition;
* Atkin–Morain ECPP, which needs the elliptic-curve group law over `Z/nZ`
  and the Goldwasser–Kilian order criterion. Mathlib's elliptic curves do not
  supply that certificate checker.

Chudnovsky's series for `1 / π` is likewise not used. Its proof needs the
theory of complex multiplication, which is not in this Mathlib snapshot.
The π bounds in `BinarySplit.lean` are Machin's formula with a proved
Taylor remainder.
-/

namespace PiPrimes.Witnesses

theorem splits_ge_one_of_pos {e : Nat} (he : e ≠ 0) : 1 ≤ splits e :=
  splits_ge_one he

/-- What the kernel evaluates for one Pocklington step. -/
def pockCheck (n f r a inv : Nat) : Bool :=
  let e1 := modexpB a n (n - 1) modexpFuel
  let e2 := modexpB a n r modexpFuel
  decide
    (splits (n - 1) ≤ modexpFuel ∧ splits r ≤ modexpFuel ∧ e1 = 1 ∧ 0 < e2 ∧
      (e2 - 1) * inv % n = 1 ∧ n ≤ f * f ∧ n - 1 = f * r ∧ 1 < n)

theorem pocklington_prime {n f r a : Nat} (hn : 1 < n) (hf : f.Prime)
    (hfac : n - 1 = f * r) (hsize : n ≤ f * f) (hpow : a ^ (n - 1) % n = 1)
    (hres : 0 < a ^ r % n) (hcop : Nat.Coprime (a ^ r % n - 1) n) : n.Prime := by
  by_contra hcomp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨hp⟩
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hmodn : a ^ (n - 1) ≡ 1 [MOD n] := by
    rw [Nat.ModEq]
    simpa [Nat.mod_eq_of_lt hn] using hpow
  have hmodp : a ^ (n - 1) ≡ 1 [MOD p] := hmodn.of_dvd hpdvd
  let x : ZMod p := a
  have hx : x ^ (n - 1) = 1 := by
    have hcast : ((a ^ (n - 1) : Nat) : ZMod p) = ((1 : Nat) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ 1 p).2 <| by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hmodp
    simpa [Nat.cast_pow, Nat.cast_one] using hcast
  have hord_n : orderOf x ∣ n - 1 := (orderOf_dvd_iff_pow_eq_one).2 hx
  have hx0 : x ≠ 0 := by
    intro hz
    have hpos : n - 1 ≠ 0 := by omega
    rw [hz] at hx
    exact zero_ne_one ((zero_pow hpos).symm.trans hx)
  have hord_p : orderOf x ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  have hresLe : 1 ≤ a ^ r % n := hres
  have hnotdvd : ¬ p ∣ a ^ r % n - 1 := by
    intro hd
    have hgcd : p ∣ Nat.gcd (a ^ r % n - 1) n := Nat.dvd_gcd hd hpdvd
    rw [hcop] at hgcd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hgcd)
  have hxr : x ^ r ≠ 1 := by
    intro hx1
    have hcast : ((a ^ r : Nat) : ZMod p) = ((1 : Nat) : ZMod p) := by
      simpa [Nat.cast_pow, Nat.cast_one] using hx1
    have hcong : a ^ r ≡ 1 [MOD p] := by
      have h := (ZMod.natCast_eq_natCast_iff' (a ^ r) 1 p).1 hcast
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using h
    have hrescong : a ^ r % n ≡ a ^ r [MOD p] := (Nat.mod_modEq (a ^ r) n).of_dvd hpdvd
    have h1 : 1 ≡ a ^ r % n [MOD p] := (hrescong.trans hcong).symm
    have hdvd : p ∣ a ^ r % n - 1 := h1.dvd'
    exact hnotdvd hdvd
  have hf_ord : f ∣ orderOf x := by
    have hdvd : orderOf x ∣ f * r := by simpa [hfac] using hord_n
    by_contra hnf
    have hcf : Nat.Coprime f (orderOf x) := (hf.coprime_iff_not_dvd).2 hnf
    have hdiv : orderOf x ∣ r := hcf.symm.dvd_of_dvd_mul_right (by simpa [Nat.mul_comm] using hdvd)
    exact hxr ((orderOf_dvd_iff_pow_eq_one).1 hdiv)
  have hfp : f ∣ p - 1 := Nat.dvd_trans hf_ord hord_p
  have hbig : f + 1 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    have : f ≤ p - 1 := Nat.le_of_dvd (by omega) hfp
    omega
  have hlt : f * f < (f + 1) * (f + 1) := by
    have : (f + 1) * (f + 1) = f * f + (2 * f + 1) := by ring
    omega
  have hcontr : n < n :=
    calc
      n ≤ f * f := hsize
      _ < (f + 1) * (f + 1) := hlt
      _ ≤ p * p := Nat.mul_le_mul hbig hbig
      _ ≤ n := by simpa [Nat.pow_two] using hsq
  exact Nat.lt_irrefl _ hcontr

theorem pocklington_of_check {n f r a inv : Nat} (hf : f.Prime)
    (h : pockCheck n f r a inv = true) : n.Prime := by
  simp only [pockCheck, decide_eq_true_eq] at h
  rcases h with ⟨hs1, hs2, he1, he2, hinv, hsize, hfac, hn⟩
  have hpow := modexpB_eq (a := a) (m := n) (e := n - 1) (fuel := modexpFuel) hs1
  have hord := modexpB_eq (a := a) (m := n) (e := r) (fuel := modexpFuel) hs2
  apply pocklington_prime hn hf hfac hsize
  · rw [← hpow]; exact he1
  · rw [← hord]; exact he2
  · rw [← hord]
    exact Nat.coprime_of_mul_modEq_one inv <| by
      rw [Nat.ModEq]
      simpa [Nat.mod_eq_of_lt hn] using hinv

end PiPrimes.Witnesses
