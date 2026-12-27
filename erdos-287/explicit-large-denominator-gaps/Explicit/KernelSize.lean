import Explicit.FullBound
namespace Explicit.Design
open LargeGaps Finset MeasureTheory Real
noncomputable section
variable {ι β : Type*} [Fintype ι] [MeasurableSpace β] {μ : Measure β}
variable {k H p : ℕ} (D : Design k H p) (A : Spectrum ι μ)
def momentWeight (z : β) := ∏ i, (‖A.x z i‖^2*‖A.y z i‖^2)

theorem moment_ge (z : β) : 1 ≤ momentWeight A z := by
  apply one_le_prod₀
  intro i _
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ((A.hx z i).trans (Complex.re_le_norm _)))
    (one_le_pow₀ ((A.hy z i).trans (Complex.re_le_norm _)))

theorem kernel_weight (z : β) :
    ‖∏ i, A.x z i * A.y z i / (A.x z i + A.y z i)‖ ≤ momentWeight A z := by
  rw [norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  have x := (A.hx z i).trans (Complex.re_le_norm _)
  have y := (A.hy z i).trans (Complex.re_le_norm _)
  have a : 1 ≤ ‖A.x z i + A.y z i‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re]
    linarith [A.hx z i,A.hy z i]
  rw [norm_div,norm_mul]
  exact (div_le_self (by positivity) a).trans
    (mul_le_mul (le_self_pow₀ x (by decide)) (le_self_pow₀ y (by decide)) (norm_nonneg _) (sq_nonneg _))

theorem multiplier_floor {L : ℝ} (b : 10 ≤ L) {d : ℕ} (m : d ≤ H) :
    L⁻¹^(2*H) ≤ D.multiplierAt d L⁻¹ := by
  have a : 1 ≤ L := by linarith
  have c := D.large
  have z := (Local.constant_bounds (by omega : 2 ≤ H) D.small_primes).1
  have e : exp 2 ≤ L := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  rw [exp_neg] at z
  have u : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ a
  have v : 0 < L⁻¹ := by positivity
  have j : L⁻¹ ≤ Local.constant H D.forbidden :=
    (inv_anti₀ (exp_pos _) e).trans z
  rw [multiplierAt]
  refine (pow_le_pow_of_le_one v.le u (by omega : d+1 ≤ 2*H)).trans ?_
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_left j (pow_nonneg v.le d)).trans
    (le_mul_of_one_le_right (mul_nonneg (pow_nonneg v.le d) (v.le.trans j)) (one_le_pow₀ D.boost_one))
end
end Explicit.Design
