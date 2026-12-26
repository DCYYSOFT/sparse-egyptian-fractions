import LargeGaps.PrimeError
namespace LargeGaps
open Filter Finset
open scoped Topology

theorem log_saving {x : ℕ → ℝ} {B : ℝ} (h : ℕ) (hb : 0 ≤ B)
    (hs : ∀ᶠ n : ℕ in atTop, x n ^ 2 ≤ B * ((n:ℝ)/(1+Real.log n)^(h+1))^2) :
    Tendsto (fun n : ℕ => x n * Real.log n ^ h / n) atTop (𝓝 0) := by
  have t := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have l := tendsto_const_nhds.div_atTop (a := B+1) t
  apply squeeze_zero_norm' _ l
  filter_upwards [hs,eventually_gt_atTop 1] with n hn np
  have p := Real.log_pos (show (1:ℝ)<n by exact_mod_cast np)
  have u : |x n| ≤ (B+1)*((n:ℝ)/(Real.log n)^(h+1)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    apply hn.trans
    apply mul_le_mul (by nlinarith) _ (sq_nonneg _) (sq_nonneg _)
    gcongr
    linarith
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (pow_nonneg p.le h),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right u
    (pow_nonneg p.le h)) (Nat.cast_nonneg n)).trans
  simp only [Function.comp_apply,pow_succ]
  exact le_of_eq (by field_simp)

namespace Design
variable {h : ℕ} {δ : ℝ}

theorem weighted_limit (hd : 0 < δ) (hu : δ < 1/8) (E : ℕ → ℕ → ℝ)
    {K : ℝ} (hk : 0 ≤ K)
    (triv : ∀ᶠ N : ℕ in atTop, ∀ q ∈ Icc 1 ⌊(N:ℝ)^(2*δ)⌋₊,
      0 ≤ E N q ∧ E N q ≤ K*N*(1+Real.log N) * (2:ℝ)^q.primeFactors.card / q)
    (bv : ∀ d : ℕ, ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ N : ℕ in atTop,
      ∑ q ∈ Icc 1 ⌊(N:ℝ)^(2*δ)⌋₊, E N q ≤ V*N/(1+Real.log N)^d) :
    Tendsto (fun N : ℕ => weightedErrors h δ E N * Real.log N ^ (h-1) / N)
      atTop (𝓝 0) := by
  let W := (multBase (Fin (h-1)):ℝ)+1
  obtain ⟨J,hj⟩ := exists_nat_gt (2*W^2)
  obtain ⟨V,hv,H⟩ := bv (J+2+2*(h-1+1))
  apply log_saving _ (mul_nonneg hv hk)
  filter_upwards [triv,H,eventually_ge_atTop 1] with N u v np
  have n : (1:ℝ) ≤ N := by exact_mod_cast np
  have lo : 1 ≤ ⌊(N:ℝ)^(2*δ)⌋₊ := Nat.le_floor (by simpa using Real.one_le_rpow n (show 0 ≤ 2*δ by positivity))
  have hi : ⌊(N:ℝ)^(2*δ)⌋₊ ≤ N := Nat.floor_le_of_le
    (by simpa using Real.rpow_le_rpow_of_exponent_le n (show 2*δ ≤ 1 by linarith))
  exact bv_transfer N _ J _ W K V lo hi hk hv (by linarith) (E N)
    (fun q m => (u q m).1) (fun q m => (u q m).2) v
end Design
end LargeGaps
