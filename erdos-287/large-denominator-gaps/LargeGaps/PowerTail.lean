import LargeGaps.PrimeBessel
import LargeGaps.Powers
namespace LargeGaps
open Finset Filter ArithmeticFunction Chebyshev
open scoped Topology
noncomputable section

theorem tail_square :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, R^16 ≤ N →
      (R:ℝ)^2*(2*Real.sqrt (2*N)*Real.log (2*N))^2 ≤ (N:ℝ)^2 := by
  have t := (polylog_zero (by norm_num : (1/2:ℝ)<1) 2).const_mul 32
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 2]
    with N h hn R hr
  have p : (0:ℝ) < N := by positivity
  have l := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have r : (R:ℝ)^2 ≤ (N:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) p.le,← pow_mul]
    exact_mod_cast (show R^4 ≤ N by
      by_cases z : R = 0
      · simp [z]
      exact (Nat.pow_le_pow_right (by omega : 0 < R) (by decide : 4 ≤ 16)).trans hr)
  have g := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ N by exact_mod_cast hn)
  rw [← mul_div_assoc,div_lt_one p] at h
  rw [Real.log_mul (by norm_num) p.ne',mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (N:ℝ)^(1/2:ℝ)*(2^2*(2*N)*(2*Real.log N)^2) := by
      have := Real.log_pos (by norm_num : (1:ℝ)<2)
      gcongr
      linarith
    _ = 32*((N:ℝ)^(1/2:ℝ)*Real.log N^2)*N := by ring
    _ ≤ _ := by rw [sq (N:ℝ)]; exact mul_le_mul_of_nonneg_right h.le p.le

theorem nonprime_sum {N : ℕ} (hn : 2 ≤ N) :
    (∑ n ∈ Ioc N (2*N) with ¬n.Prime, vonMangoldt n) ≤ 2*Real.sqrt (2*N)*Real.log (2*N) := by
  have e := psi_sub_theta_le (show (1:ℝ) ≤ ((2*N:ℕ):ℝ) by exact_mod_cast (by omega : 1 ≤ 2*N))
  rw [psi_eq_sum_Icc,theta_eq_sum_Icc,Nat.floor_natCast] at e
  let S := Icc 0 (2*N)
  have eq : (∑ n ∈ S with n.Prime, Real.log n) = ∑ n ∈ S with n.Prime, vonMangoldt n :=
    sum_congr rfl fun n m => (vonMangoldt_apply_prime (mem_filter.mp m).2).symm
  rw [eq,sub_eq_of_eq_add' (sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt).symm] at e
  push_cast at e
  apply le_trans _ e
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  exact filter_subset_filter _ fun n m => mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp m).2⟩
end
end LargeGaps
