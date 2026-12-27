import Explicit.MovedEstimate
import Explicit.PartialSum
namespace Explicit
open Real Finset
theorem tiny_reciprocal {N : ℕ} (a : 10 ≤ log N) :
    ∑ q ∈ tinyPrimes N, 1/(q:ℝ) ≤ 100*(log N)^(1/8:ℝ) := by
  have l : 0 < log N := by linarith
  have n : 2 ≤ N := by
    by_contra! g
    interval_cases N <;> norm_num at l
  have sub : tinyPrimes N ⊆ insert 2 ((Ioc 2 N).filter Nat.Prime) := by
    intro q h
    obtain ⟨p,t⟩ := (tiny_mem l).mp h
    have g : q ≤ N := by
      exact_mod_cast (log_le_log_iff (by exact_mod_cast p.pos : (0:ℝ) < q)
        (by positivity : (0:ℝ) < N)).mp
        (((div_le_iff₀ l).mp t).trans (by linarith))
    have b := p.two_le
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun r =>
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,g⟩,p⟩)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity :
    ∀ q ∈ insert 2 ((Ioc 2 N).filter Nat.Prime), q ∉ tinyPrimes N → 0 ≤ 1/(q:ℝ))).trans ?_
  rw [sum_insert (by simp)]
  have b := Sieve.reciprocal_interval (by decide : 2 ≤ 2) n
  have y := log_two_gt_d9
  have p : 0 < log 2 := by linarith
  have g : -1 ≤ log (log 2) := by
    have r := log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [log_inv] at r
    linarith [show (log 2)⁻¹ ≤ 2 by rw [inv_le_iff_one_le_mul₀ p]; linarith]
  have r := log_le_sub_one_of_pos (show 0 < (log N)^(1/8:ℝ) by positivity)
  rw [log_rpow l] at r
  have v : 1 / log 2 ≤ 2 := by rw [div_le_iff₀ p]; linarith
  have f : 1 ≤ (log N)^(1/8:ℝ) := one_le_rpow (by linarith) (by norm_num)
  norm_num only [Nat.cast_ofNat] at b ⊢
  have z := mul_le_mul_of_nonneg_left
    (show log (log N) - log (log 2) + 1/log 2 ≤ 8*(log N)^(1/8:ℝ) by linarith)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  unfold Sieve.recip at b
  linarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
    (by positivity : 0 ≤ 8*(log N)^(1/8:ℝ))]
end Explicit
