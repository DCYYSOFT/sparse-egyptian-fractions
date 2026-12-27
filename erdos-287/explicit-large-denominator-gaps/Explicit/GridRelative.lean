import Explicit.GridRaw
namespace Explicit.Mark.Observable
open Real Geometry Distribution Products
noncomputable section
variable {k H p M : ℕ} (o : Observable) (g : Mesh) (D : Design k H p) (l : 1940400 ≤ log H)
theorem grid_relative (m : onset H ≤ M) (a : Label k) (u : ℕ → ℝ)
    (c : ∀ n ∈ D.grid (scale M), |u n| ≤ exp (10^76)) (y : (k:ℝ) ≤ exp 2800000)
    {R : ℝ} (r : R = (D.energy m l).J ∨ R = (D.energy m l).K) :
    let W := D.weights l (scale M)
    |W.raw (fun n => o.original D (scale M) a n*u n)/R-
      W.raw (fun n => o.approxAt g D (scale M) a n*u n)/R| ≤ 3/10^50 := by
  intro W
  let S : Scales W k := (D.actual l m).S
  have v : R = S.J ∨ R = S.K := r
  have t : 0 < R := v.elim (fun e => e.symm ▸ S.jp) (fun e => e.symm ▸ S.kp)
  have b := S.mesh_cost y v
  have h := Design.repeat_relative D.large m (D.relative_all m l R
    (by rcases r with rfl|rfl <;> simp))
  rw [← sub_div,abs_div,abs_of_pos t,div_le_iff₀ t]
  refine (o.raw_error g D l m a u c).trans ?_
  unfold W at b
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ) < 10^50)]
  linarith only [b,h]
end
end Explicit.Mark.Observable
