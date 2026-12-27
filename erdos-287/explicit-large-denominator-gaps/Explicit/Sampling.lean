import Explicit.SampleSum
namespace Explicit.SieveBound
open MeasureTheory
noncomputable section
variable {ι : Type*} {δ : ℝ} {I : Finset ι} {a : ι → ℝ}

theorem Separated.energy (s : Separated I a δ) {f g : ℝ → ℂ} (c : Continuous f)
    (e : Continuous g) (h : ∀ y, HasDerivAt f (g y) y) :
    ∑ i ∈ I, ‖f (a i)‖^2 ≤
      2*δ⁻¹ * (∫ y in (0:ℝ)..1, ‖f y‖^2) + δ * (∫ y in (0:ℝ)..1, ‖g y‖^2) := by
  have p := s.pos
  let F := fun y => ‖f y‖^2
  let G := fun y => δ⁻¹ * F y + δ * ‖g y‖^2
  have k : Continuous F := c.norm.pow 2
  have l : Continuous G := by unfold G;fun_prop
  have z (y) : 0 ≤ G y := by unfold G F;positivity
  have d (y) : -(2 * inner ℝ (f y) (g y)) ≤ G y := by
    have v := (neg_le_abs (inner ℝ (f y) (g y))).trans (abs_real_inner_le_norm _ _)
    unfold G F
    apply le_of_mul_le_mul_left _ p
    rw [mul_add,← mul_assoc δ δ⁻¹,mul_inv_cancel₀ p.ne']
    nlinarith only [mul_le_mul_of_nonneg_left v p.le,sq_nonneg (‖f y‖ - δ*‖g y‖)]
  have t (i : ι) (_ : i ∈ I) := sample (x := a i) p k
    (show Continuous (fun y => 2 * inner ℝ (f y) (g y)) by fun_prop) l
    (fun y => (h y).norm_sq) d z
  refine (Finset.sum_le_sum t).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (s.sum k (fun _ => sq_nonneg _))
    (inv_nonneg.mpr p.le)) (s.sum l z)).trans_eq ?_
  unfold G F
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring
end
end Explicit.SieveBound
