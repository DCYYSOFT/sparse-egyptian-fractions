import Explicit.BandInsert
namespace Explicit.Lattice
open Mark Real Finset Filter Topology
noncomputable section
variable {i : Entry} {m j : ℕ}

theorem band_approx (p : 0 < j) (q : 0 < m) (w : 1 ≤ eps*m) (h : 5 ≤ i.val) :
    |m*expect m (raw i j m)-bandSum m i/s i| ≤ 1/10^18*bandSum m i := by
  rw [band_insert q h,bandSum,mul_sum,sum_div,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k u => ?_)
  have v := band_range q h u
  rw [← mul_div_assoc,div_right_comm,← sub_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    (pair_main p q (ramp_support i).1 (supported i).2.1 v.2.2 w) (by positivity)

theorem raw_main (p : 0 < j) (i : Entry) :
    ∀ᶠ m : ℕ in atTop, |m*expect m (raw i j m)-main i| ≤ 1/10^15 := by
  have u := (Tendsto.const_mul_atTop eps_pos tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  obtain ⟨a,b,c,d⟩ := supported i
  have t : 0 < s i := (eps_pos.trans a).trans_le b
  by_cases l : i.val < 5
  · filter_upwards [u,eventually_gt_atTop 0] with m w q
    have f : expect m (raw i j m) = pair m (profile j m (s i)) (profile j m (z i)) := by
      unfold raw pair
      simp only [Mark.multiplicity,ite_eq_left l,one_mul]
    rw [main,ite_eq_left l,f]
    exact (pair_main p q (ramp_support i).1 b
      (show s i*m ≤ (m:ℝ) by nlinarith [Nat.cast_pos (α := ℝ) |>.mpr q]) w).trans (by norm_num)
  have h := Nat.le_of_not_gt l
  have e := (Metric.tendsto_nhds.mp (band_limit h)) (1/10^18) (by norm_num)
  filter_upwards [u,eventually_gt_atTop 0,e] with m w q r
  rw [Real.dist_eq] at r
  have g := main_bound i
  rw [main,ite_eq_right l,abs_le] at g
  have z := (div_le_iff₀ t).mp g.2
  have y : bandSum m i ≤ 4 := by linarith [(abs_lt.mp r).2]
  have f : 1/101 ≤ s i := by linarith [(ramp_support i).2,eps_pos]
  rw [main,ite_eq_right l]
  refine (abs_sub_le _ (bandSum m i/s i) _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos t]
  have k : |bandSum m i-log (upper i/lower i)|/s i ≤ 101/10^18 :=
    (div_le_iff₀ t).mpr (by linarith only [r,f])
  linarith only [k,band_approx p q w h,y]
end
end Explicit.Lattice
