import Explicit.Blaschke
namespace Explicit.Distribution
open Complex Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
variable {c a z : ℂ} {f : ℂ → ℂ}

theorem mirror_deriv (c a z : ℂ) : HasDerivAt (mirror c a) (-conj (a-c)) z := by
  simpa only [mul_one] using!
    (((hasDerivAt_id' z).sub_const c).const_mul (conj (a-c))).const_sub ((3/2:ℂ)^2)

theorem mirror_ne (u : dist a c < 5/4) (h : dist z c ≤ 3/2) :
    mirror c a z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (mirror_lower u h))

theorem quotient_log {A F B : ℂ → ℂ}
    (i : A z ≠ 0) (m : F z ≠ 0) (w : B z ≠ 0)
    (j : DifferentiableAt ℂ A z) (d : DifferentiableAt ℂ F z) (t : DifferentiableAt ℂ B z) :
    logDeriv ((A * (F/B)) / (fun _ => (3/2:ℂ))) z =
      logDeriv A z + (logDeriv F z - logDeriv B z) := by
  have x : (F/B) z ≠ 0 := div_ne_zero m w
  have y : (A*(F/B)) z ≠ 0 := mul_ne_zero i x
  have r : DifferentiableAt ℂ (F/B) z := d.div t w
  rw [logDeriv_div z y (show (fun _ : ℂ => (3/2:ℂ)) z ≠ 0 by norm_num)
    (j.mul r) (differentiableAt_const _),logDeriv_const,Pi.zero_apply,sub_zero,
    logDeriv_mul z i x j r,logDeriv_div z m w d t]

theorem peel_log (u : dist a c < 5/4) (v : f a = 0)
    (h : dist z c ≤ 3/2) (d : DifferentiableAt ℂ f z) (m : f z ≠ 0) :
    -(logDeriv f z).re ≤ -(logDeriv (peel f c a) z).re - (1/(z-a)).re + 4 := by
  have ne : z ≠ a := by rintro rfl;contradiction
  let l := fun s : ℂ => s-a
  have w : l z ≠ 0 := sub_ne_zero.mpr ne
  have t : HasDerivAt l 1 z := (hasDerivAt_id' z).sub_const a
  have g : peel f c a =ᶠ[𝓝 z] (mirror c a * (f/l)) / (fun _ => (3/2:ℂ)) := by
    filter_upwards [eventually_ne_nhds ne] with x r
    exact peel_formula v r
  have i := mirror_ne u h
  have j := mirror_deriv c a z
  have E : (logDeriv (mirror c a) z).re ≤ 4 := by
    refine (re_le_norm _).trans ?_
    rw [logDeriv_apply,j.deriv,norm_div,norm_neg,norm_conj,div_le_iff₀ (norm_pos_iff.mpr i)]
    rw [dist_eq_norm] at u
    linarith [mirror_lower (a := a) (c := c) (by rwa [dist_eq_norm]) h]
  have H := (logDeriv_congr_nhds g).self_of_nhds.trans
    (quotient_log i m w j.differentiableAt d t.differentiableAt)
  have hl : logDeriv l z = 1/(z-a) := by rw [logDeriv_apply,t.deriv]
  rw [H,hl,add_re,sub_re]
  linarith only [E]

theorem peel_gain (u : dist a c < 5/4) (v : f a = 0) (w : f c ≠ 0) :
    6/5*‖f c‖ ≤ ‖peel f c a c‖ := by
  have ne : c ≠ a := by rintro rfl;contradiction
  rw [peel_formula v ne,norm_div,norm_mul,norm_div,mirror,sub_self,mul_zero,sub_zero,
    norm_pow,norm_div]
  norm_num
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  rw [dist_comm,dist_eq_norm] at u
  field_simp
  nlinarith [norm_pos_iff.mpr w]
end
end Explicit.Distribution
