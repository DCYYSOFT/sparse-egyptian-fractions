import LargeGaps.DyadicEnergy
namespace LargeGaps.PrimitiveChar
open Finset ArithmeticFunction
noncomputable section

theorem all_energy :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Finset PrimitiveChar) (R : ℕ), 0 < R → (∀ x ∈ I, x.q ≤ R) →
      ∀ Y : ℕ, R^18 ≤ Y → ∀ z : ℕ → ℂ, (∀ n ∈ Ioc 0 Y, ‖z n‖ ≤ vonMangoldt n) →
      energy I 0 Y z ≤ (C*Y)^2 := by
  obtain ⟨A,ap,d⟩ := dyadic_energy
  refine ⟨6*A+1,by linarith,?_⟩
  intro I R rp h Y hy z u
  have yp : 0 < Y := lt_of_lt_of_le (by positivity : 0 < R^18) hy
  let k := Nat.log 2 Y + 1
  have low : Y < 2^k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y
  have hi : 2^k ≤ 2*Y := by
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 yp.ne')
  let f := fun n => if n ≤ Y then z n else 0
  have uf (n : ℕ) (m : n ∈ Ioc 0 (2^k)) : ‖f n‖ ≤ vonMangoldt n := by
    unfold f
    split
    · exact u _ (mem_Ioc.mpr ⟨(mem_Ioc.mp m).1,by assumption⟩)
    rw [norm_zero]; exact vonMangoldt_nonneg
  have eq : energy I 0 Y z = energy I 0 (2^k) f := by
    unfold energy
    apply sum_congr rfl
    intro x _
    have s : (Ioc 0 (2^k)).filter (fun n => n ≤ Y) = Ioc 0 Y := by
      ext n; simp only [mem_filter,mem_Ioc]; omega
    simp only [f,ite_mul,zero_mul,← sum_filter,s]
  rw [eq]
  apply (d I R rp h k f uf).trans
  have e : (2:ℝ)^k ≤ 2*Y := by exact_mod_cast hi
  have r : (R:ℝ)^18 ≤ Y := by exact_mod_cast hy
  calc
    _ ≤ A*(2*(Y:ℝ))^2 + A*(2*Y)*Y := by gcongr
    _ = 6*A*(Y:ℝ)^2 := by ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
end
end LargeGaps.PrimitiveChar
