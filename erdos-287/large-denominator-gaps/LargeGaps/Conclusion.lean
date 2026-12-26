import LargeGaps.PrimeUnconditional
import LargeGaps.Joint
namespace LargeGaps
open Filter Finset

theorem analytic_input : AnalyticInput := by
  intro g m r d hm hg odds rl ru dp du first second
  have gp : 0 < g := by omega
  have rp : 0 < r := by linarith
  let δ := min d (1/1000)
  have de : δ ≤ d := min_le_left _ _
  have ds : δ ≤ 1/1000 := min_le_right _ _
  have pos : 0 < δ := lt_min dp (by norm_num)
  obtain ⟨v⟩ := short_weight hm rp odds
  obtain ⟨C,hc,bound⟩ := rough_loss rp v
  refine ⟨lineEnergy v.v,C,v.pos,v.budget,hc,?_⟩
  intro u hu hu' budget
  refine ⟨weightScale g δ,fun k => correlation δ (g*k),scale_grows gp pos,
    correlation_eventually gp pos,?_⟩
  filter_upwards [coord_small gp pos hu,(depth_grows gp).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 2] with k cut dep hk s a b ha hb
  obtain ⟨w,hw,c,_,sc⟩ := s.lines.screen_exists (12*(g*k)+1)
  let D : Design s.lines a b δ :=
    ⟨w,c,sc,by omega,hk.trans (Nat.le_mul_of_pos_left _ gp),dep,ha,hb,pos,de.trans_lt du⟩
  have wd : 2*(g*k) ≤ D.w := by change 2*(g*k) ≤ w; omega
  have wx : 12*(g*k-1) ≤ D.w := by change 12*(g*k-1) ≤ w; omega
  have localMeans : D.LocalMeans v.v u C :=
    ⟨fun i => D.prime_unconditional i wx ds hu hu' cut.le,
      bound D wd hu (by linarith) cut.le,
      joint_input D wd rl ru (by linarith) (by linarith) v⟩
  exact D.establish v localMeans rp (by linarith) hu hu' (by linarith) cut.le (by omega)

theorem consecutive_large_factors : TheoremOne := count_from_moments analytic_input

theorem large_denominator_gaps : Target := reduction consecutive_large_factors

end LargeGaps
