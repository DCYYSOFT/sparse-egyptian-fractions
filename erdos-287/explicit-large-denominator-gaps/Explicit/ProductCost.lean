import Explicit.InducedMoment
namespace Explicit.Products
open Real Distribution LargeGaps Finset SieveBound
noncomputable section
variable {H M F p : ℕ} {l u : ℝ} {w t : Window} {ws : List Window}

theorem product_cost (h : 10000 ≤ H) (m : onset H ≤ M) (d : Clear (scale M) p)
    (s : Span H (scale M) l u) (g : valid (scale M) w) (j : valid (scale M) t)
    (len : (w::t::ws).length ≤ 2*10^70) (f : 0 < F) (S : Finset ℕ)
    (v : ∀ q ∈ S, F*q ∈ Icc 1 (maxLevel (scale M))) :
    ∑ q ∈ S, Design.copies (3*H) q * err (scale M) p F l u (w::t::ws) q ≤
      scale M * exp (-Z (scale M)/12) := by
  have e := induction_weight (by omega : 1 ≤ H) f S v
  have a := triple_cost (by omega : 1 ≤ H) f S v (family (scale M) p) PrimitiveChar.q
    (fun x => ‖probeAt ⌊l⌋₊ ⌊u⌋₊ (coeff (w::t::ws)) x‖) (fun x _ => x.pos)
    (fun _ _ => norm_nonneg _)
  have b := a.trans (mul_le_mul (moment_scale h m (by omega : 8*(3*H) ≤ 40*H))
    (e1_product h m d s g j len (fun _ i => family_mem i))
    (sum_nonneg fun _ _ => by unfold conductorWeight;positivity) (exp_pos _).le)
  simp only [err,mul_add,sum_add_distrib]
  have z := Z_lower h m
  have y : (scale M:ℝ)*exp (-Z (scale M)) ≤ scale M*exp (-Z (scale M)/10) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have k := mul_le_mul y (e.trans (moment_scale h m le_rfl))
    (sum_nonneg fun _ _ => by unfold Design.copies;positivity) (by positivity)
  rw [mul_sum,mul_comm ((scale M:ℝ)*exp (-Z (scale M)/10))] at k
  simp only [mul_left_comm ((scale M:ℝ)*exp (-Z (scale M)))] at k
  refine (add_le_add k b).trans ?_
  rw [← two_mul,mul_left_comm (exp _) (scale M:ℝ),mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (by linarith [tiny_const h m] :
    2 ≤ exp (Z (scale M)/100)) (by positivity)).trans ?_
  simp only [← exp_add,exp_le_exp]
  linarith
end
end Explicit.Products
