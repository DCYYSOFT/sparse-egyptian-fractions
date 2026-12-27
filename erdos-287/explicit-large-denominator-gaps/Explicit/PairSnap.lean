import Explicit.PairClean
namespace Explicit.Design
open Real Geometry Products Finset Mark Distribution
noncomputable section
set_option maxRecDepth 8192
open scoped Classical
variable {k H p M n : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k}

theorem pair_snap (m : onset H ≤ M) (a b : Label k) (w : ShortChoice) (o : Observable)
    (g : Mesh) (i : n ∈ D.grid (scale M)) :
    |clean D a (o.original D (scale M) a) n*w.test D (scale M) b n -
      clean D a (o.approxAt g D (scale M) a) n*w.test D (scale M) b n| ≤
      (1/10^150)*(D.majorSquare (scale M) a b w.left n + D.majorSquare (scale M) a b w.right n) := by
  by_cases y : rough (scale M) (D.F n a)
  · rw [← sub_mul,abs_mul,majorSquare,majorSquare,ite_eq_left y,ite_eq_left y,
      ShortChoice.test,abs_mul,abs_mul,← mul_assoc,← mul_assoc]
    have e := mul_le_mul (o.clean_close g D m a i) (D.factor_point m i b w)
      (abs_nonneg _) (exp_pos _).le
    have t : exp (-(10:ℝ)^197)*8 ≤ 1/10^150 := by
      rw [exp_neg,inv_mul_eq_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith only [add_one_le_exp ((10:ℝ)^197)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (e.trans t) (abs_nonneg _))
      (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have r := sq_nonneg (|D.shortAt (scale M) b w.left n|-|D.shortAt (scale M) b w.right n|)
    rw [sub_sq,sq_abs,sq_abs] at r
    linarith [sq_nonneg (D.shortAt (scale M) b w.left n),sq_nonneg (D.shortAt (scale M) b w.right n)]
  · simp [clean,majorSquare,y,o.original_zero D a y,o.approx_zero g D m a i y]
end
end Explicit.Design
