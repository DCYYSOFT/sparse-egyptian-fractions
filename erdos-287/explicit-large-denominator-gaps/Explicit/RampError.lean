import Explicit.RampLower
namespace Explicit.Distribution
open Finset Real LargeGaps
noncomputable section
variable {q X : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem re_prefix (u : χ ≠ 1) (n : ℕ) : |∑ i ∈ range n, valueRe χ i| ≤ q := by
  unfold valueRe
  rw [← Complex.re_sum]
  exact (Complex.abs_re_le_norm _).trans (char_prefix u n)

theorem residual_small {x n : ℝ} (h : 0 < n) (a : n ≤ x) : |residual x n| ≤ 1 := by
  have t := h.trans_le a
  obtain ⟨u,v,w⟩ := ripple_bounds (show 0 ≤ x/n by positivity)
  have g : n/(2*x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have r : 0 ≤ n/(2*x) := by positivity
  rw [residual,abs_le]
  constructor <;> nlinarith [mul_nonneg r u, mul_le_mul_of_nonneg_left
    (show ripple (x/n) ≤ 1 by linarith) r]

theorem residual_bound (u : χ ≠ 1) (h : 0 < X) :
    |∑ d ∈ Ioc 0 X, residual X d * valueRe χ d| ≤ (3+log X)*q := by
  let f := fun n : ℕ => residual X n
  let G := fun n => ∑ i ∈ range n, valueRe χ i
  have t := sum_Ioc_by_parts f (valueRe χ) h
  simp only [smul_eq_mul] at t
  change |∑ d ∈ Ioc 0 X, f d * valueRe χ d| ≤ _
  rw [t]
  have c (n : ℕ) (v : 0 < n) (w : n ≤ X) : |f n * G n| ≤ q := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (residual_small (by positivity : (0:ℝ)<n) (Nat.cast_le.mpr w))).trans (re_prefix u n)
  have b : |f X * G (X+1)| ≤ q := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (residual_small (by positivity : (0:ℝ)<X) le_rfl)).trans (re_prefix u _)
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add b (c 1 (by decide) h))) (abs_sum_le_sum_abs _ _)).trans ?_)
  have m : ∑ i ∈ Icc 1 X, (1:ℝ)/i ≤ 1+log X := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
      using harmonic_le_one_add_log X
  rw [show (3+log X)*q = q+q+(1+log X)*(q:ℝ) by ring]
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m (Nat.cast_nonneg q))
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (show Ioc 0 (X-1) ⊆ Icc 1 X by intro i g; simp at g ⊢; omega) (by intros; positivity))
  intro i g
  obtain ⟨a,d⟩ := mem_Ioc.mp g
  rw [abs_mul]
  have w := residual_diff (by positivity : (0:ℝ) < i) (Nat.cast_le.mpr (show i ≤ X by omega))
  unfold f
  rw [Nat.cast_add,Nat.cast_one]
  exact mul_le_mul w (re_prefix u _) (abs_nonneg _) (by positivity)
end
end Explicit.Distribution
