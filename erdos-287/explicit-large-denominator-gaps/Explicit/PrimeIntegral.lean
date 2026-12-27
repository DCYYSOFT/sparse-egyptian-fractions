import Explicit.ReciprocalPrime
namespace Explicit.Products
open Real Design Distribution MeasureTheory
noncomputable section
variable {H M : ℕ} {a b : ℝ}

def primeCount (a b : ℝ) := ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card

theorem prime_integral (h : 10000 ≤ H) (m : onset H ≤ M) (s : Strip (scale M) a b) :
    |(primeCount a b:ℝ) - ∫ x in a..b, (log x)⁻¹| ≤ 3*b*exp (-Y (scale M)/3) := by
  let E := exp (-Y (scale M)/3)
  let f := fun x => (log x)⁻¹
  have w := s.one_log h m
  have p := s.pos
  have t := s.ord
  have g (x : ℝ) (i : x ∈ Set.Icc a b) := w.trans (log_le_log p i.1)
  have y (x : ℝ) (i : x ∈ Set.Icc a b) :
      HasDerivAt f (-x⁻¹ / (log x)^2) x :=
    (Real.hasDerivAt_log (p.trans_le i.1).ne').inv (by linarith [g x i])
  have r : ContinuousOn (deriv f) (Set.Icc a b) := by
    have z : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun _ i => (p.trans_le i.1).ne'
    have c := Real.continuousOn_log.mono (show Set.Icc a b ⊆ {0}ᶜ from fun _ i => z _ i)
    exact (((continuousOn_id.inv₀ z).neg).div (c.pow 2)
      (fun x i => pow_ne_zero _ (by linarith [g x i]))).congr (fun x i => (y x i).deriv)
  have j : (primeCount a b:ℝ) = ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * thetaWeight n := by
    unfold primeCount
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases u : n.Prime
    · have e := log_pos (show (1:ℝ) < n by exact_mod_cast u.one_lt)
      simp [f,thetaWeight,u,e.ne']
    · simp [thetaWeight,u]
  rw [j,abel_integral thetaWeight p.le t (fun x i => (y x i).differentiableAt) r]
  have k (x : ℝ) (i : x ∈ Set.Icc a b) :
      |f x * (totalAt thetaWeight x - x)| ≤ b*E := by
    have z := g x i
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((s.error h m x i).trans
      (mul_le_mul_of_nonneg_right i.2 (exp_pos _).le))
    rw [show f x = (log x)⁻¹ from rfl,abs_inv,abs_of_pos (by linarith : 0 < log x)]
    exact inv_le_one_of_one_le₀ z
  have d : |∫ x in a..b, deriv f x * (totalAt thetaWeight x - x)| ≤ E * |b-a| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x i
    rw [Set.uIoc_of_le t] at i
    have o := Set.Ioc_subset_Icc_self i
    have z := p.trans_le o.1
    have l := g x o
    rw [Real.norm_eq_abs,abs_mul,(y x o).deriv,abs_div,abs_neg,abs_of_pos (by positivity),
      abs_of_pos (by nlinarith : 0 < (log x)^2)]
    refine (mul_le_mul (div_le_self (by positivity) (one_le_pow₀ l))
      (s.error h m x o) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [inv_mul_cancel_left₀ z.ne']
  rw [abs_of_nonneg (sub_nonneg.mpr t)] at d
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (k b ⟨t,le_rfl⟩) (k a ⟨le_rfl,t⟩))) d).trans ?_)
  change _ ≤ 3*b*E
  linarith only [mul_pos p (show 0 < E from exp_pos _)]
end
end Explicit.Products
