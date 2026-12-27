import Explicit.CompositeMean
namespace Explicit.Mark.Observable
open Real Finset Geometry Products Distribution
noncomputable section
variable {k H p M : ℕ} (o : Observable) (g : Mesh) (D : Design k H p) (l : 1940400 ≤ log H)

def meshMain (j : ℕ) := o.eval primeValue + o.totalVolume g j

theorem discrete_mean (m : onset H ≤ M) (c : Clear (scale M) p)
    (y : (k:ℝ) ≤ exp 2800000) (a : Label k) :
    let N := scale M
    |(D.weights l N).raw (o.original D N a)/(D.energy m l).J -
      (o.eval primeValue + D.common l m a * o.totalVolume g (1000*H))| ≤ 3/10^15 := by
  intro N
  have z := o.grid_relative g D l m a (fun _ => 1)
    (fun _ _ => by rw [abs_one];exact one_le_exp (by positivity)) y (Or.inl rfl)
  simp only [mul_one] at z
  exact (abs_sub_le _ _ _).trans ((add_le_add z (o.approx_mean g D l m c a)).trans (by norm_num))

theorem discrete_transfer (m : onset H ≤ M) (c : Clear (scale M) p)
    (y : (k:ℝ) ≤ exp 2800000) (a : Label k)
    (b : |o.meshMain g (1000*H)| ≤ 2500) :
    let N := scale M
    |(D.weights l N).raw (o.original D N a)/(D.energy m l).J -
      o.meshMain g (1000*H)| ≤ 6/10^15 := by
  intro N
  have e : |o.totalVolume g (1000*H)| ≤ 2501 := by
    unfold meshMain at b
    have v := abs_le.mp o.prime_eval
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2])
  have j := mul_le_mul (D.common_close l m a) e (abs_nonneg _) (by norm_num)
  rw [← abs_mul,sub_mul,one_mul] at j
  refine (abs_sub_le _ _ _).trans ((add_le_add (o.discrete_mean g D l m c y a) ?_).trans
    (by norm_num : (3:ℝ)/10^15+1/10^18*2501 ≤ 6/10^15))
  rw [meshMain,add_sub_add_left_eq_sub]
  exact j
end
end Explicit.Mark.Observable
