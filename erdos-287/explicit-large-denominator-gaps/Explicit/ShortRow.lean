import Explicit.SharpConvolution
namespace Explicit.SieveBound
open LargeGaps Finset
noncomputable section
variable {l r m : ℕ} (b : ArithmeticFunction ℝ) (x : PrimitiveChar)
theorem row_eq (p : 0 < m) (a : ArithmeticFunction ℝ) :
    (∑ n ∈ Ioc 0 r with l < m*n ∧ m*n ≤ r, afVal a m * afVal b n * x.val (m*n)) =
    (afVal a m * x.val m) * block (Ioc (l/m) (r/m)) (afVal b) x := by
  have e : (Ioc 0 r).filter (fun n => l < m*n ∧ m*n ≤ r) = Ioc (l/m) (r/m) := by
    ext n
    rw [mem_filter,mem_Ioc,mem_Ioc,Nat.div_lt_iff_lt_mul p,Nat.le_div_iff_mul_le p,mul_comm m n]
    exact ⟨fun h => h.2,fun h => ⟨⟨Nat.pos_of_ne_zero (by rintro rfl;simp at h),
      (Nat.le_mul_of_pos_right _ p).trans h.2⟩,h⟩⟩
  rw [e,block,mul_sum]
  exact sum_congr rfl fun n _ => by rw [x.mult];ring

theorem short_row (ne : x.χ ≠ 1) (p : 0 < r)
    (mono : MonotoneOn b (Set.Icc 1 r)) (nn : ∀ n ∈ Icc 1 r, 0 ≤ b n) :
    ‖block (Ioc (l/m) (r/m)) (afVal b) x‖ ≤ b r * (2*x.q) := by
  let _ : NeZero x.q := ⟨x.pos.ne'⟩
  have z := nn r (mem_Icc.mpr ⟨p,le_rfl⟩)
  by_cases t : 0 < r/m
  · have v := Nat.div_le_self r m
    have d (k : ℕ) (u : k ∈ Ico 1 (r/m)) :
        ‖afVal b (k+1)-afVal b k‖ ≤ b (k+1)-b k := by
      obtain ⟨i,j⟩ := mem_Ico.mp u
      rw [afVal,afVal,← Complex.ofReal_sub,Complex.norm_of_nonneg
        (sub_nonneg.mpr (mono ⟨i,by omega⟩ ⟨by omega,by omega⟩ (by omega)))]
    refine (char_abel (a := l/m) ne (afVal b) b t d).trans ?_
    rw [afVal,Complex.norm_of_nonneg (nn 1 (mem_Icc.mpr ⟨le_rfl,p⟩)),add_comm,add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right (mono ⟨t,v⟩ ⟨p,le_rfl⟩ v) (by positivity)
  rw [block,Ioc_eq_empty (fun h => t (lt_of_le_of_lt (Nat.zero_le _) h)),sum_empty,norm_zero]
  positivity
end
end Explicit.SieveBound
