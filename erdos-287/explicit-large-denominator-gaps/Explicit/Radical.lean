import Explicit.Size
namespace Explicit.Geometry
open Finset

def raw (H : ℕ) (T : Finset ℕ) :=
  primorial (H^2) * ∏ a ∈ T, ∏ b ∈ T, max 1 (a-b)
def Q (H : ℕ) (T : Finset ℕ) := ∏ p ∈ (raw H T).primeFactors, p
variable {H a b p : ℕ} {T : Finset ℕ}

theorem raw_pos (H : ℕ) (T : Finset ℕ) : 0 < raw H T :=
  Nat.mul_pos (primorial_pos _) (prod_pos fun _ _ => prod_pos fun _ _ => by omega)
theorem Q_pos (H : ℕ) (T : Finset ℕ) : 0 < Q H T :=
  prod_pos fun _ m => (Nat.prime_of_mem_primeFactors m).pos
theorem Q_dvd (H : ℕ) (T : Finset ℕ) : Q H T ∣ raw H T := Nat.prod_primeFactors_dvd _

theorem Q_prime (hp : p.Prime) : p ∣ Q H T ↔ p ∣ raw H T := by
  exact ⟨fun h => h.trans (Q_dvd _ _),fun h =>
    dvd_prod_of_mem id (hp.mem_primeFactors h (raw_pos _ _).ne')⟩

theorem Q_small (hp : p.Prime) (h : p ≤ H^2) : p ∣ Q H T := by
  apply (Q_prime hp).mpr
  exact dvd_mul_of_dvd_left (dvd_prod_of_mem id
    (show p ∈ (H^2).primesLE from Nat.mem_primesLE.mpr ⟨h,hp⟩)) _

theorem Q_diff (hp : p.Prime) (u : a ∈ T) (v : b ∈ T) (m : b < a)
    (g : a ≡ b [MOD p]) : p ∣ Q H T := by
  apply (Q_prime hp).mpr
  apply dvd_mul_of_dvd_right
  have h : p ∣ max 1 (a-b) := by
    rw [max_eq_right (Nat.sub_pos_of_lt m)]
    exact (Nat.modEq_iff_dvd' m.le).mp g.symm
  exact h.trans ((dvd_prod_of_mem (fun i => max 1 (a-i)) v).trans
    (dvd_prod_of_mem (fun j => ∏ i ∈ T, max 1 (j-i)) u))

theorem Q_omit (t : p ≠ 1 → p.Prime ∧ H^2 < p) (h : Sieve.apart p T) :
    p.Coprime (Q H T) := by
  by_cases m : p = 1
  · simp [m]
  obtain ⟨hp,g⟩ := t m
  apply Nat.Coprime.of_dvd_right (Q_dvd H T)
  apply Nat.Coprime.mul_right
  · rw [primorial_eq_prod_primesLE,Nat.coprime_prod_right_iff]
    intro q z
    have r := Nat.mem_primesLE.mp z
    exact (Nat.coprime_primes hp r.2).mpr (by omega)
  · refine Nat.coprime_prod_right_iff.mpr fun i u => Nat.coprime_prod_right_iff.mpr fun j v => ?_
    by_cases l : j < i
    · rw [max_eq_right (Nat.sub_pos_of_lt l),hp.coprime_iff_not_dvd]
      intro e
      exact l.ne (h m j v i u ((Nat.modEq_iff_dvd' l.le).mpr e))
    simp [Nat.sub_eq_zero_of_le (le_of_not_gt l)]
end Explicit.Geometry
