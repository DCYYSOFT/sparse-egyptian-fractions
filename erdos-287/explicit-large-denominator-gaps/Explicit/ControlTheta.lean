import Explicit.PairLayer
import Explicit.ControlLog
namespace Explicit.Design
open Geometry Finset Real Mark Distribution
noncomputable section
set_option maxRecDepth 8192
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b) (w : ShortChoice)

theorem control_theta :
    |D.pairAvg l m h (fun n => indicator D a n * w.test D (scale M) b n) -
      D.against l m h w (fun x => thetaWeight x/log (scale M))| ≤ 1/10^50 := by
  refine D.pair_comparison l m h _ _ _ _ ?_
    ((D.guard_bound l m h w.left).trans (D.guard_mean l m h w.j _ (by
      unfold ShortChoice.left;split <;> simp)))
    ((D.guard_bound l m h w.right).trans (D.guard_mean l m h w.j _ (Or.inr rfl)))
  intro n i
  by_cases y : rough (scale M) (D.F n a)
  · rw [← sub_mul,abs_mul,majorSquare,majorSquare,ite_eq_left y,ite_eq_left y,
      ShortChoice.test,abs_mul,abs_mul,← mul_assoc,← mul_assoc]
    have e := mul_le_mul (D.theta_close l m a i) (D.factor_point m i b w)
      (abs_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (e.trans (by norm_num : (1:ℝ)/10^152*8 ≤ 1/10^150)) (abs_nonneg _))
      (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have r := sq_nonneg (|D.shortAt (scale M) b w.left n|-|D.shortAt (scale M) b w.right n|)
    rw [sub_sq,sq_abs,sq_abs] at r
    linarith [sq_nonneg (D.shortAt (scale M) b w.left n),sq_nonneg (D.shortAt (scale M) b w.right n)]
  have z : ¬(D.F n a).Prime := fun t => y (D.prime_rough m (mem_filter.mp i).1 t)
  simp [indicator,thetaWeight,z,majorSquare,y]
end
end Explicit.Design
