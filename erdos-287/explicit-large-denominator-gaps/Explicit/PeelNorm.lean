import Explicit.UniformPrime
namespace Explicit.Distribution
open Complex Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
variable {c a z : ℂ} {f : ℂ → ℂ}

theorem peel_norm (u : dist a c < 5/4) (v : f a = 0)
    (h : dist z c ≤ 3/2) (d : DifferentiableAt ℂ f z) (m : f z ≠ 0) :
    ‖logDeriv f z‖ ≤ ‖logDeriv (peel f c a) z‖ + 4 + 1/dist z a := by
  have ne : z ≠ a := by rintro rfl;contradiction
  let l := fun s : ℂ => s-a
  have w : l z ≠ 0 := sub_ne_zero.mpr ne
  have t : HasDerivAt l 1 z := (hasDerivAt_id' z).sub_const a
  have g : peel f c a =ᶠ[𝓝 z] (mirror c a * (f/l)) / (fun _ => (3/2:ℂ)) := by
    filter_upwards [eventually_ne_nhds ne] with x r
    exact peel_formula v r
  have i := mirror_ne u h
  have j := mirror_deriv c a z
  have E : ‖logDeriv (mirror c a) z‖ ≤ 4 := by
    rw [logDeriv_apply,j.deriv,norm_div,norm_neg,norm_conj,div_le_iff₀ (norm_pos_iff.mpr i)]
    rw [dist_eq_norm] at u
    linarith [mirror_lower (a := a) (c := c) (by rwa [dist_eq_norm]) h]
  have H := (logDeriv_congr_nhds g).self_of_nhds.trans
    (quotient_log i m w j.differentiableAt d t.differentiableAt)
  have hl : logDeriv l z = 1/(z-a) := by rw [logDeriv_apply,t.deriv]
  rw [hl] at H
  have g : logDeriv f z = logDeriv (peel f c a) z - logDeriv (mirror c a) z + 1/(z-a) := by
    rw [H];ring
  rw [g,dist_eq_norm]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl E)) ?_)
  rw [norm_div,norm_one]
end
end Explicit.Distribution
