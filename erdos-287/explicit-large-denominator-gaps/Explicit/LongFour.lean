import Explicit.LongResidue
import LargeGaps.FourSum
namespace Explicit.Design
open Geometry LargeGaps Finset
open scoped Classical SchwartzMap
noncomputable section
variable {k H p q B m P d N T : ℕ} (D : Design k H p) (e : Order k H 2) (i j : Fin 2)
variable (f : D.PathIndex B q)
variable {M : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ → ℂ}
theorem mixed_congr {f g : ℕ → ℕ → ℂ}
    (eq : ∀ m ∈ M, ∀ d ∈ Icc 1 (P^2), f m d = g m d) :
    expand_four P M a₁ a₂ a₃ a₄ f = expand_four P M a₁ a₂ a₃ a₄ g := by
  unfold expand_four doubleWeight
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  apply congrArg (fun z : ℂ => a₁ a * a₂ b * z)
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  dsimp only
  split
  · rename_i h
    rw [eq _ h _ (lcm_range ha hb)]
  · rfl
theorem mixed_double (S T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) :
    (∑ n ∈ T, doubleWeight S a₁ a₂ (f n) * z n) =
      doubleWeight S a₁ a₂ (fun a b => ∑ n ∈ T, f n a b * z n) := by
  simp only [doubleWeight,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [mul_sum]
theorem mixed_sum (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) :
    (∑ n ∈ T, expand_four P M a₁ a₂ a₃ a₄ (f n) * z n) =
      expand_four P M a₁ a₂ a₃ a₄ (fun m d => ∑ n ∈ T, f n m d * z n) := by
  unfold expand_four
  rw [mixed_double]
  apply congrArg (doubleWeight _ _ _)
  funext a b
  rw [mixed_double]
  apply congrArg (doubleWeight _ _ _)
  funext x y
  split <;> simp_all
theorem mixed_product (n : ℕ) :
    doubleWeight (Icc 1 P) a₁ a₂ (fun a b => if a.lcm b ∣ n then 1 else 0) =
      divisorSum P a₁ n * divisorSum P a₂ n := by
  rw [divisorSum,divisorSum,sum_mul_sum]
  unfold doubleWeight
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : a ∣ n <;> by_cases k : b ∣ n <;> simp [Nat.lcm_dvd_iff,h,k]
end
end Explicit.Design
