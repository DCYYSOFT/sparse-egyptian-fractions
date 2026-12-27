import Explicit.LogKernel
namespace Explicit.Products
open Real Design Distribution MeasureTheory
noncomputable section
variable {H M : ℕ} {a b : ℝ}

theorem reciprocal_error (h : 10000 ≤ H) (m : onset H ≤ M) (s : Strip (scale M) a b) :
    |(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocal n * thetaWeight n) - log (log b / log a)| ≤
      (2+4*log (scale M))*exp (-Y (scale M)/3) := by
  let E := exp (-Y (scale M)/3)
  have w := s.one_log h m
  have p := s.pos
  have t := s.ord
  have g (x : ℝ) (i : x ∈ Set.Icc a b) := w.trans (log_le_log p i.1)
  have d (x : ℝ) (i : x ∈ Set.Icc a b) :=
    (reciprocal_diff (p.trans_le i.1) (g x i)).differentiableAt
  rw [← integral_reciprocal p w t,abel_integral thetaWeight p.le t d (reciprocal_cont p w)]
  have k (x : ℝ) (i : x ∈ Set.Icc a b) :
      |reciprocal x * (totalAt thetaWeight x - x)| ≤ E := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (s.error h m x i) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (exp_pos _).le (reciprocal_bound (p.trans_le i.1) (g x i)).1
  have z : 0 ∉ Set.uIcc a b := by rw [Set.uIcc_of_le t];exact fun i => p.not_ge i.1
  have c : IntervalIntegrable (fun x : ℝ => 2*x⁻¹*E) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuousOn_const.mul (continuousOn_id.inv₀ (fun _ i y => z (y ▸ i)))).mul continuousOn_const)
  have e : |∫ x in a..b, deriv reciprocal x * (totalAt thetaWeight x - x)| ≤
      ∫ x in a..b, 2*x⁻¹*E := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le t _ c
    filter_upwards with x i
    have j := Set.Ioc_subset_Icc_self i
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left (s.error h m x j) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (reciprocal_bound (p.trans_le j.1) (g x j)).2 (exp_pos _).le
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    integral_inv z,log_div (p.trans_le t).ne' p.ne'] at e
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    (k b ⟨t,le_rfl⟩) (k a ⟨le_rfl,t⟩))) e).trans ?_)
  have j : 0 < E := exp_pos _
  change _ ≤ _ * E
  linarith only [mul_le_mul_of_nonneg_right (by linarith [s.high] :
    2*(log b-log a) ≤ 4*log (scale M)) j.le]
end
end Explicit.Products
