import Explicit.TwoOrder
namespace Explicit.Design
open Geometry Real Finset Mark
noncomputable section
variable {k H p M n : ℕ} (D : Design k H p)
theorem grid_marks (m : onset H ≤ M) (g : n ∈ D.grid (scale M)) (a : Label k) (i : Entry) :
    |marks (scale M) (D.F n a) i| ≤ 8 := by
  classical
  unfold marks
  split
  · norm_num
  next h =>
    rw [abs_of_nonneg (by positivity)]
    have t : (2450:ℝ) ≤ lo i := by
      exact_mod_cast ((intervals i).2.2.2.2 (by omega)).1
    have v := D.log_pos_scale m
    have b := log_le_log (Nat.cast_pos.mpr (D.positive n a))
      (D.image_upper m (mem_filter.mp g).1 a).le
    rw [log_mul ((exp_pos _).trans (onset_lower m)).ne' (exp_pos _).ne',log_exp] at b
    let F := D.F n a
    let S := F.primeFactors.filter fun q => lower i < coord (scale M) q ∧ coord (scale M) q ≤ upper i
    have d : ∏ q ∈ S, q ∣ F :=
      (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
    have u (q : ℕ) (r : q ∈ S) : 0 < q :=
      (Nat.prime_of_mem_primeFactors (mem_filter.mp r).1).pos
    have z := log_le_log (Nat.cast_pos.mpr (prod_pos u))
      (Nat.cast_le.mpr (Nat.le_of_dvd (D.positive n a) d))
    rw [Nat.cast_prod,log_prod (fun q r => (Nat.cast_pos.mpr (u q r)).ne')] at z
    have y : ∑ _q ∈ S, (1/5)*log (scale M) ≤ ∑ q ∈ S, log q := by
      refine sum_le_sum fun q r => (le_div_iff₀ v).mp ?_
      exact le_trans (by unfold lower;linarith : 1/5 ≤ lower i) (mem_filter.mp r).2.1.le
    rw [sum_const,nsmul_eq_mul] at y
    change (S.card:ℝ) ≤ 8
    apply le_of_mul_le_mul_right _ v
    linarith [y.trans z,D.window_log m]
end
end Explicit.Design
