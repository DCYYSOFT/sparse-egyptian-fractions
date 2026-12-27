import Explicit.DesignE4
namespace Explicit.Products
open Real Finset Distribution
noncomputable section
variable {n H M : ℕ}

theorem omega_log (a : 0 < n) :
    ∑ q ∈ n.primeFactors, log q ≤ log n := by
  have b : 0 < ∏ q ∈ n.primeFactors, q :=
    prod_pos fun q m => (Nat.prime_of_mem_primeFactors m).pos
  have c := Nat.le_of_dvd a (Nat.prod_primeFactors_dvd n)
  have t := log_le_log (Nat.cast_pos.mpr b) (Nat.cast_le.mpr c)
  rw [Nat.cast_prod,log_prod (fun q m =>
    (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors m).pos).ne')] at t
  exact t

theorem omega_split {L : ℝ} (p : 1 ≤ L) (a : 0 < n) (e : log n ≤ 10*L) :
    n.primeFactors.card * log L ≤ 22*L := by
  have t : 0 < L := by linarith
  let S := Ioc 0 ⌊√L⌋₊
  have r : (S.card:ℝ) ≤ √L := by
    simpa [S] using Nat.floor_le (sqrt_nonneg L)
  have b : √L * log L ≤ 2*L := by
    have g := log_le_sub_one_of_pos (sqrt_pos.mpr t)
    rw [log_sqrt t.le] at g
    nlinarith [mul_le_mul_of_nonneg_left g (sqrt_nonneg L),sq_sqrt t.le,sqrt_nonneg L]
  have k (q : ℕ) (i : q ∈ n.primeFactors) :
      log L ≤ 2*log q + (if q ∈ S then log L else 0) := by
    by_cases h : q ∈ S
    · rw [ite_eq_left h];linarith [log_natCast_nonneg q]
    rw [ite_eq_right h]
    have j : √L < q := (Nat.floor_lt (sqrt_nonneg _)).mp
      (lt_of_not_ge fun u => h (mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors i).pos,u⟩))
    have u := log_le_log (sqrt_pos.mpr t) j.le
    rw [log_sqrt t.le] at u
    linarith
  have g := sum_le_sum k
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at g
  have c : ((n.primeFactors.filter (· ∈ S)).card:ℝ) ≤ √L := by
    exact (Nat.cast_le.mpr (card_le_card (fun _ i => (mem_filter.mp i).2))).trans r
  linarith [mul_le_mul_of_nonneg_right c (log_nonneg p),omega_log a]

theorem loglog_room (h : 10000 ≤ H) (l : 1940400 ≤ log H) (m : onset H ≤ M) :
    10^80*(H:ℝ) ≤ log (log (scale M)) := by
  have g : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have y : (10:ℝ)^80 ≤ H := by
    rw [← log_le_log_iff (by positivity) g,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have j := log_le_log (by positivity) (onset_power h m)
  rw [log_pow,Nat.cast_mul,Nat.cast_pow] at j
  norm_num at j
  linarith only [j,sq_nonneg (H:ℝ),mul_le_mul_of_nonneg_right y g.le,
    mul_le_mul_of_nonneg_right l (sq_nonneg (H:ℝ))]
end
end Explicit.Products
