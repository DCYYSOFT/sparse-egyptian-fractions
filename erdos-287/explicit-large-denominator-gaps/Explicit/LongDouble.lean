import Explicit.LongFour
namespace Explicit.Design
open Geometry LargeGaps Finset
noncomputable section
def restrictQ (q : ℕ) (u : ℕ → ℂ) (x : ℕ) := if x.Coprime q then u x else 0

theorem lcm_prime_to (x y q : ℕ) : (x.lcm y).Coprime q ↔ x.Coprime q ∧ y.Coprime q := by
  refine ⟨fun h => ⟨Nat.Coprime.of_dvd_left (Nat.dvd_lcm_left _ _) h,
    Nat.Coprime.of_dvd_left (Nat.dvd_lcm_right _ _) h⟩,fun h => ?_⟩
  exact Nat.Coprime.of_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    (h.1.mul_left h.2)

theorem long_double (P q n : ℕ) (u v : ℕ → ℂ) :
    doubleWeight (Icc 1 P) u v (fun x y => if x.lcm y ∣ n ∧ (x.lcm y).Coprime q then 1 else 0) =
      divisorSum P (restrictQ q u) n * divisorSum P (restrictQ q v) n := by
  rw [← mixed_product]
  unfold doubleWeight
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : x.Coprime q <;> by_cases k : y.Coprime q <;>
    simp [restrictQ,lcm_prime_to,h,k] <;> split_ifs <;> first | rfl | tauto
end
end Explicit.Design
