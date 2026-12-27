import Explicit.BoxMean
namespace Explicit.Design
open Geometry Finset LargeGaps Real Filter Products Distribution
open scoped Topology
noncomputable section
set_option maxRecDepth 8192
variable {k H p M d : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)

theorem box_limit (m : onset H ≤ M) (c : Clear (scale M) p) (a : Label k) (g : Mesh)
    (x : Fin d → g.cells) (lo : 2 ≤ d) (hi : d ≤ 2*10^70) :
    let N := scale M
    let ws := g.box N x
    |(D.weights l N).raw (fun n => coeff ws (D.F n a)) -
      D.boxFactor a N ws * D.primeMain l (D.oneOrder a) N| ≤
      N*exp (-Distribution.Z N/12) := by
  intro N ws
  have y : ws.length = d := by simp [ws,Mesh.box]
  have v := D.log_pos_scale m
  have b : ∀ w ∈ ws, valid N w := by
    intro w i
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp i
    exact (g.cell (x t)).valid (scale_pos D.large m) v
  refine le_trans ?_ (D.box_cost m c a ws b (by omega) (by omega))
  apply le_of_tendsto (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (D.prime_limit l (D.oneOrder a) m))).abs
  filter_upwards [eventually_ge_atTop (D.ceiling N)] with B h
  exact D.finite_box l m a ws b (by omega) (fun _ => box_rough g v x) h

open Distribution in
theorem relative_box (h : 10000 ≤ H) (m : onset H ≤ M) {W : ℝ}
    (v : exp (-((H:ℝ)^10)) ≤ W * (log (scale M))^H / scale M) :
    scale M*exp (-Distribution.Z (scale M)/12)*√(log (scale M)) ≤ W := by
  have n := scale_pos h m
  have t := log_ten h m
  have y : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have q : 0 < log (scale M) := by linarith
  have e : (log (scale M))^(H+1) ≤ exp (Distribution.Z (scale M)/10000) := by
    refine (pow_le_pow_left₀ q.le (le_add_of_nonneg_left zero_le_one) _).trans
      (log_absorb h m le_rfl ?_)
    have u : (10000:ℝ) ≤ H := by exact_mod_cast h
    push_cast
    exact (by nlinarith : (H:ℝ)+1 ≤ (H:ℝ)^2).trans (pow_le_pow_right₀ y (by decide))
  have j : √(log (scale M)) ≤ log (scale M) := by nlinarith [sq_sqrt q.le]
  apply le_of_mul_le_mul_right _ (pow_pos q H)
  refine le_trans ?_ ((le_div_iff₀ n).mp v)
  rw [pow_succ] at e
  have r := (mul_le_mul_of_nonneg_left j (pow_pos q H).le).trans e
  have b := mul_le_mul_of_nonneg_right r (exp_pos (-Distribution.Z (scale M)/12)).le
  rw [← exp_add] at b
  have z := b.trans (exp_le_exp.mpr (show Distribution.Z (scale M)/10000 +
    -Distribution.Z (scale M)/12 ≤ -((H:ℝ)^10) by linarith [saving_ten h m,Z_lower h m]))
  linarith only [mul_le_mul_of_nonneg_right z n.le]
end
end Explicit.Design
