import Explicit.MarkTotient
namespace Explicit.Design
open Geometry LargeGaps Real Filter Mark Finset Distribution
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (w : ShortChoice)
def controlCommon (m : onset H ≤ M) :=
  ∑ q ∈ w.markSet (scale M), D.normalMark l e w m q/q.totient

theorem control_close (m : onset H ≤ M) (c : Clear (scale M) p) :
    |D.controlCommon l e w m - w.target| ≤ 1/10^15 := by
  let V := w.baseEnergy (1000*H)
  let T := ∑ q ∈ w.markSet (scale M), 1/(q:ℝ)
  have x : |T - w.massFactor| ≤ 1/10^40 := w.mark_mass D.large m
  have y := w.factor_range.2
  have t : T ≤ 3 := by linarith [(abs_le.mp x).2]
  have b : |D.controlCommon l e w m - T*V| ≤ T*(2/10^18) := by
    unfold T controlCommon V
    rw [sum_mul,← sum_sub_distrib,sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q h => D.mark_close l e w m c h)
  have j := mul_le_mul x (w.base_bound D.smooth_order) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,sub_mul] at j
  have z : |T*V-w.massFactor*V| ≤ 1/10^40*101 := j
  have g : |w.massFactor*V-w.target| ≤ 4/10^20 := w.energy_target D.smooth_order
  refine (abs_sub_le _ (T*V) _).trans ((add_le_add b
    ((abs_sub_le _ (w.massFactor*V) _).trans (add_le_add z g))).trans ?_)
  linarith only [t]

theorem control_bound (m : onset H ≤ M) (c : Clear (scale M) p) :
    |D.controlCommon l e w m| ≤ 101 := by
  linarith only [D.control_close l e w m c,w.target_bound,
    abs_sub_abs_le_abs_sub (D.controlCommon l e w m) w.target]
end
end Explicit.Design
