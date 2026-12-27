import Explicit.OmegaRoom
namespace Explicit.Products
open Real Finset Distribution LargeGaps
noncomputable section
variable {n H M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem omega_room (h : 10000 ≤ H) (l : 1940400 ≤ log H) (m : onset H ≤ M)
    (a : 0 < n) (b : log n ≤ 10*log (scale M)) :
    (2:ℝ)^n.primeFactors.card ≤ exp (log (scale M)/(10^76*H)) := by
  have p : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have j := omega_split (by linarith [Design.log_ten h m]) a b
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp,le_div_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) p.le
  have r : log 2*(10^76*H) ≤ log (log (scale M))/22 := by
    linarith only [loglog_room h l m,e,p]
  linarith only [j,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) n.primeFactors.card)]

theorem point_cost (h : 10000 ≤ H) (l : 1940400 ≤ log H) (m : onset H ≤ M)
    (c : Fintype.card ι ≤ H) {F : ι → ℕ} (a : ∀ i, 0 < F i)
    (b : ∀ i, log (F i) ≤ 10*log (scale M)) {G : (ι → ℝ) → ℝ}
    (g : ∀ r, (∀ i, 0 ≤ r i) → |G r| ≤ 1) :
    |sieveSum F G (log (scale M))⁻¹| ≤ exp (log (scale M)/10^76) := by
  have v : 0 < log (scale M) := by linarith [Design.log_ten h m]
  have y : 1 < scale M := by exact_mod_cast ((log_pos_iff (scale_pos h m).le).mp v)
  have p : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  unfold sieveSum
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun r i =>
    LargeGaps.coeff_bound g y r fun j => Nat.pos_of_dvd_of_pos ((mem_squareTuples a).mp i j).1 (a j))).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,squareTuples,Fintype.card_piFinset,Nat.cast_prod]
  let C := log (scale M)/(10^76*H)
  trans ∏ _i : ι, exp C
  · refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have r := sf_count (F i) (a i) ((F i).divisors.filter Squarefree)
      (fun _ j => Nat.dvd_of_mem_divisors (mem_filter.mp j).1) (fun _ j => (mem_filter.mp j).2)
    exact (Nat.cast_le.mpr r).trans (by rw [Nat.cast_pow,Nat.cast_ofNat];exact omega_room h l m (a i) (b i))
  rw [prod_const,card_univ,← exp_nat_mul,exp_le_exp]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (show 0 ≤ C by unfold C;positivity)).trans_eq ?_
  unfold C
  field_simp
end
end Explicit.Products
