import Explicit.NextPoint
import Mathlib.Data.Nat.GCD.BigOperators
namespace Explicit.Sieve
open Finset
def V (H : ℕ) := Nat.factorial 12 * primorial (2*H)
theorem V_pos (H : ℕ) : 0 < V H := Nat.mul_pos (Nat.factorial_pos _) (primorial_pos _)

theorem small_dvd {H p : ℕ} (hp : p.Prime) (m : p ≤ 2*H) :
    Nat.factorial 12 * p ∣ V H := by
  exact Nat.mul_dvd_mul_left _ (dvd_prod_of_mem id (show p ∈ (2*H).primesLE from
    Nat.mem_primesLE.mpr ⟨m,hp⟩))

theorem V_bound {H : ℕ} (h : 10000 ≤ H) : V H ≤ H^H := by
  have s := (show Nat.factorial 12 ≤ 2^30 by decide).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 30 ≤ H by omega))
  refine (Nat.mul_le_mul s (primorial_le_four_pow (2*H))).trans ?_
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem V_clean {H p q : ℕ} {T : Finset ℕ} (h : 10000 ≤ H) (m : q ∈ support H p T) :
    (V H).Coprime q := by
  obtain ⟨a,b⟩ := (mem_filter.mp m).2
  apply Nat.Coprime.symm
  apply Nat.Coprime.mul_right
  · rw [b.coprime_iff_not_dvd,b.dvd_factorial]
    omega
  · rw [primorial_eq_prod_primesLE,Nat.coprime_prod_right_iff]
    intro r t
    obtain ⟨l,g⟩ := Nat.mem_primesLE.mp t
    exact (Nat.coprime_primes b g).mpr (by omega)
end Explicit.Sieve
