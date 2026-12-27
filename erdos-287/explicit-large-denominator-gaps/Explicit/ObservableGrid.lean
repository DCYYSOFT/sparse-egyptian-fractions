import Explicit.Observable
namespace Explicit.Mark.Observable
open Real Geometry Products Distribution
noncomputable section
set_option maxRecDepth 8192
variable {k H p M n : ℕ} (o : Observable) (g : Mesh) (D : Design k H p)

def original (N : ℕ) (a : Label k) (n : ℕ) := o.eval (U (1000*H) N (D.F n a))
def approxAt (N : ℕ) (a : Label k) (n : ℕ) :=
  o.eval primeValue * indicator D a n + boxTotal g (1000*H) o.eval N (D.F n a)

theorem original_size (m : onset H ≤ M) (a : Label k) (t : n ∈ D.grid (scale M)) :
    |o.original D (scale M) a n| ≤ exp (10^74) :=
  o.size (fun i => (actual_size D m a t i).trans (exp_le_exp.mpr (by norm_num)))

theorem original_zero {N : ℕ} (a : Label k) (r : ¬rough N (D.F n a)) :
    o.original D N a n = 0 := by
  unfold original
  rw [show U (1000*H) N (D.F n a) = (fun _ => 0) from funext fun _ => ite_eq_right r,o.zero]

theorem approx_zero (m : onset H ≤ M) (a : Label k) (t : n ∈ D.grid (scale M))
    (r : ¬rough (scale M) (D.F n a)) : o.approxAt g D (scale M) a n = 0 := by
  have b : ¬ (D.F n a).Prime := fun u => r (D.prime_rough m (Finset.mem_filter.mp t).1 u)
  rw [approxAt,total_zero g _ _ (D.log_pos_scale m) r,indicator,ite_eq_right b,mul_zero,add_zero]

theorem approx_size (m : onset H ≤ M) (a : Label k) (n : ℕ) :
    |o.approxAt g D (scale M) a n| ≤ exp (10^76) := by
  have b : |o.eval primeValue| ≤ exp (10^74) := by
    apply o.size
    intro i
    unfold primeValue
    split
    · rw [abs_one];exact one_le_exp (by positivity)
    · rw [abs_zero];exact (exp_pos _).le
  have y := o.total_size g (D.log_pos_scale m) (Nat.mul_pos (by decide : 0 < 1000) D.dim_pos) (D.F n a)
  have h : exp ((10:ℝ)^74)+exp (10^75) ≤ exp (10^76) := by
    refine (add_le_add (exp_le_exp.mpr (by norm_num : (10:ℝ)^74 ≤ 10^75)) le_rfl).trans ?_
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp];norm_num
  unfold approxAt
  refine (abs_add_le _ _).trans ((add_le_add ?_ y).trans h)
  unfold indicator
  split <;> simp [b,(exp_pos _).le]
end
end Explicit.Mark.Observable
