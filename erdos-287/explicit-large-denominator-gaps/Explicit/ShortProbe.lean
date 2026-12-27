import Explicit.ShortRow
namespace Explicit.SieveBound
open LargeGaps Finset
noncomputable section
variable {r D : ℕ} {K : ℝ}
theorem short_probe (l : ℕ) (a b : ArithmeticFunction ℝ) (x : PrimitiveChar)
    (ne : x.χ ≠ 1) (p : 0 < r) (k : 0 ≤ K)
    (bd : ∀ m ∈ Ioc 0 r, |a m| ≤ K)
    (cutoff : ∀ m, D < m → a m = 0)
    (mono : MonotoneOn b (Set.Icc 1 r)) (nn : ∀ n ∈ Icc 1 r, 0 ≤ b n) :
    ‖probeAt l r (a*b) x‖ / x.q ≤ 2*D*K*b r := by
  have q : (0:ℝ) < x.q := by exact_mod_cast x.pos
  have z := nn r (mem_Icc.mpr ⟨p,le_rfl⟩)
  rw [div_le_iff₀ q,probeAt_mul,sharpBlock]
  refine (norm_sum_le _ _).trans ?_
  let B := K * (b r * (2*x.q))
  refine le_trans (sum_le_sum (g := fun m => if m ≤ D then B else 0) ?_) ?_
  · intro m t
    rw [row_eq b x (mem_Ioc.mp t).1]
    split
    · have v : ‖afVal a m * x.val m‖ ≤ K := by
        rw [norm_mul,afVal,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (x.bound _)).trans (bd m t)
      rw [norm_mul]
      exact mul_le_mul v (short_row b x ne p mono nn) (norm_nonneg _) k
    · rename_i e
      simp [afVal,cutoff m (lt_of_not_ge e)]
  · rw [← sum_filter,sum_const,nsmul_eq_mul]
    have w : ((Ioc 0 r).filter fun m => m ≤ D) ⊆ Ioc 0 D :=
      fun m t => mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp t).1).1,(mem_filter.mp t).2⟩
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card w))
      (by unfold B;positivity : 0 ≤ B)).trans_eq ?_
    rw [Nat.card_Ioc,Nat.sub_zero]
    unfold B
    ring
end
end Explicit.SieveBound
