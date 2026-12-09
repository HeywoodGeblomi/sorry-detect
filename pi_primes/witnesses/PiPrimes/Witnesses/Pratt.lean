module

public import Mathlib.NumberTheory.LucasPrimality

@[expose] public section

/-!
# Kernel-side lemmas for a Pratt / Lucas certificate

`Nat.lucas_primality` says `p` is prime once a witness `a : ZMod p` satisfies
`a ^ (p - 1) = 1` and `a ^ ((p - 1) / q) ≠ 1` for every prime `q` dividing
`p - 1`. The arithmetic is checked by `Nat.powMod`, which the kernel reduces
in `O(log e)` steps (`Init.Data.Nat.PowMod`). These lemmas only transport that
computation into `ZMod` and turn a complete prime-power factorization of
`p - 1` into the universal quantifier.
-/

namespace PiPrimes.Witnesses

/-- Product of prime powers, used as a factorization witness for `p - 1`. -/
def factorProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ e * factorProd t

theorem powMod_lt (b e m : ℕ) (hm : 0 < m) : Nat.powMod b e m < m := by
  rw [Nat.powMod_def]
  exact Nat.mod_lt _ hm

theorem zmod_pow_eq_powMod (a e m : ℕ) :
    (a : ZMod m) ^ e = (Nat.powMod a e m : ZMod m) := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Nat.powMod_def]

theorem zmod_pow_eq_one_of_powMod {a e m : ℕ} (h : Nat.powMod a e m = 1) :
    (a : ZMod m) ^ e = 1 := by
  rw [zmod_pow_eq_powMod, h, Nat.cast_one]

theorem zmod_pow_ne_one_of_powMod {a e m : ℕ} (hm : 1 < m)
    (h : Nat.powMod a e m ≠ 1) : (a : ZMod m) ^ e ≠ 1 := by
  intro heq
  rw [zmod_pow_eq_powMod, ← Nat.cast_one] at heq
  have hmod : Nat.powMod a e m % m = 1 % m :=
    (ZMod.natCast_eq_natCast_iff' (Nat.powMod a e m) 1 m).mp heq
  have hlt : Nat.powMod a e m < m := powMod_lt a e m (by omega)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm] at hmod
  exact h hmod

theorem prime_dvd_factorProd {q : ℕ} (hq : q.Prime) :
    ∀ fs : List (ℕ × ℕ), (∀ pe ∈ fs, (pe.1).Prime) → q ∣ factorProd fs → ∃ e, (q, e) ∈ fs
  | [], _, hd => by
      have hq1 : q = 1 := by simpa [factorProd] using hd
      exact (hq.ne_one hq1).elim
  | (p, e) :: t, hpr, hd => by
      rw [factorProd] at hd
      have hp : p.Prime := hpr (p, e) (List.mem_cons_self)
      rcases hq.dvd_mul.mp hd with h | h
      · have hqd : q ∣ p := hq.dvd_of_dvd_pow h
        have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqd
        subst hqp
        exact ⟨e, List.mem_cons_self⟩
      · have hpr' : ∀ pe ∈ t, (pe.1).Prime :=
          fun pe hmem => hpr pe (List.mem_cons_of_mem (p, e) hmem)
        obtain ⟨e', he'⟩ := prime_dvd_factorProd hq t hpr' h
        exact ⟨e', List.mem_cons_of_mem (p, e) he'⟩

end PiPrimes.Witnesses
