import LargeGaps.Expansion
namespace LargeGaps
open Finset
noncomputable section
variable {P : ℕ} {M : Finset ℕ} {u : ℕ → ℂ}

theorem lcm_range {a b : ℕ} (ha : a ∈ Icc 1 P) (hb : b ∈ Icc 1 P) :
    a.lcm b ∈ Icc 1 (P^2) := by
  obtain ⟨p,h⟩ := mem_Icc.mp ha
  obtain ⟨q,k⟩ := mem_Icc.mp hb
  exact mem_Icc.mpr ⟨Nat.lcm_pos p q,(Nat.lcm_le_mul p q).trans (by rw [sq]; exact Nat.mul_le_mul h k)⟩

theorem four_congr {f g : ℕ → ℕ → ℂ}
    (eq : ∀ m ∈ M, ∀ d ∈ Icc 1 (P^2), f m d = g m d) :
    expand_four P M u u u u f = expand_four P M u u u u g := by
  unfold expand_four doubleWeight
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  apply congrArg (fun z : ℂ => u a * u b * z)
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  dsimp only
  split
  · rename_i h
    rw [eq _ h _ (lcm_range ha hb)]
  · rfl

theorem double_sum (S T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) :
    (∑ n ∈ T, doubleWeight S u u (f n) * z n) =
      doubleWeight S u u (fun a b => ∑ n ∈ T, f n a b * z n) := by
  simp only [doubleWeight,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [mul_sum]

theorem four_sum (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) (z : ℕ → ℂ) :
    (∑ n ∈ T, expand_four P M u u u u (f n) * z n) =
      expand_four P M u u u u (fun m d => ∑ n ∈ T, f n m d * z n) := by
  unfold expand_four
  rw [double_sum]
  apply congrArg (doubleWeight _ _ _)
  funext a b
  rw [double_sum]
  apply congrArg (doubleWeight _ _ _)
  funext x y
  split <;> simp_all

def divisorSum (P : ℕ) (u : ℕ → ℂ) (n : ℕ) := ∑ a ∈ Icc 1 P, if a ∣ n then u a else 0

theorem double_square (n : ℕ) :
    doubleWeight (Icc 1 P) u u (fun a b => if a.lcm b ∣ n then 1 else 0) =
      divisorSum P u n ^ 2 := by
  rw [divisorSum,sq,sum_mul_sum]
  unfold doubleWeight
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : a ∣ n <;> by_cases k : b ∣ n <;> simp [Nat.lcm_dvd_iff,h,k]
end
end LargeGaps
