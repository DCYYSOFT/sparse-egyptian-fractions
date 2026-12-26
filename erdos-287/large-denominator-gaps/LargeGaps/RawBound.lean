import LargeGaps.Uniform
namespace LargeGaps
open Finset
variable {ι : Type*} {w : ℕ}

theorem weighted_wave (p : Above w) {t : ℝ} (ht : 0 < t) {x : ℂ} (hx : 1 ≤ x.re) :
    ‖((1/(p.val:ℝ):ℝ):ℂ)*pWave p.val x t‖ ≤ 1/(p.val:ℝ)^(1+t) := by
  rw [← shifted_power p.property.1.pos, Complex.norm_natCast_cpow_of_pos p.property.1.pos,
    Complex.neg_re,Real.rpow_neg (by positivity),one_div]
  have h : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.1.pos
  gcongr
  rw [shifted,Complex.add_re,Complex.one_re,Complex.re_ofReal_mul]
  nlinarith

theorem localU_wave (p : Above w) {t e : ℝ} (ht : 0 < t) (he : |e| ≤ 1)
    {x y : ℂ} (hx : 1 ≤ x.re) (hy : 1 ≤ y.re) :
    ‖localU e (1/p.val) (pWave p.val x t) (pWave p.val y t)‖ ≤
      6*(1/(p.val:ℝ)^(1+t)) := by
  have u := weighted_wave p ht hx
  have v := weighted_wave p ht hy
  have a := pWave_bound p.property.1.pos (zero_le_one.trans hy) ht.le
  obtain ⟨lo,_,nz⟩ := local_den (by positivity) (above_half p)
    (show ‖(e:ℂ)‖ ≤ 1 by simpa using he)
  rw [localU,mul_comm (e:ℂ),norm_div,div_le_iff₀ (norm_pos_iff.mpr nz),linear,
    mul_add,mul_neg,mul_add,← mul_assoc]
  apply (norm_add_le _ _).trans
  rw [norm_neg,norm_mul _ (pWave _ y _)]
  apply (add_le_add (norm_add_le _ _) (mul_le_of_le_one_right (norm_nonneg _) a)).trans
  nlinarith [mul_le_mul_of_nonneg_left lo (show 0 ≤ 1/(p.val:ℝ)^(1+t) by positivity)]

theorem raw_bound (w : ℕ) (s : Finset ι) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℝ, |e| ≤ 1 → ∀ x y : ι → ℂ,
      (∀ i ∈ s, 1 ≤ (x i).re) → (∀ i ∈ s, 1 ≤ (y i).re) →
      ∀ S : Finset (Above w), ‖∏ p ∈ S, raw s e x y t p.val‖ ≤ C := by
  let u := fun p : Above w => (s.card:ℝ)*(6*(1/(p.val:ℝ)^(1+t)))
  have hu : Summable u := (((Real.summable_one_div_nat_rpow.mpr
    (by linarith : 1 < 1+t)).subtype (fun p : ℕ => p.Prime ∧ w < p)).mul_left 6).mul_left _
  refine ⟨Real.exp (∑' p, u p),Real.exp_pos _,?_⟩
  intro e he x y hx hy S
  apply le_trans _ (Real.exp_le_exp.mpr (hu.sum_le_tsum S (fun p _ => by unfold u; positivity)))
  rw [Real.exp_sum,norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p _
  rw [raw]
  apply (norm_add_le _ _).trans
  rw [norm_one,add_comm]
  apply le_trans _ (Real.add_one_le_exp _)
  apply add_le_add_left
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,nsmul_eq_mul,u] using
    sum_le_sum (s := s) (fun i hi => localU_wave p ht he (hx i hi) (hy i hi))
end LargeGaps
