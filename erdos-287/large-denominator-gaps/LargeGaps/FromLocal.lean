import LargeGaps.Establish
namespace LargeGaps
open Filter Finset
open scoped Topology

def LocalInput : Prop :=
  ∀ {m g : ℕ} {r δ : ℝ}, 1/4 < r → r < 3/11 → 0 < δ → δ < 1/8 →
    (1+11*r)/4+2*δ < 1 → 7*r/2+5*δ/2 < 1 →
    ∀ v : ShortWeight m g r, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : ℝ}, 0 < u → u < 1 → 2*δ+2*r+u < 1 →
      ∀ {h : ℕ} {L : Lines (Fin h)} {a b : ℝ} (D : Design L a b δ),
        2*h ≤ D.w → spacing δ h * 2^scaleCount h ≤ u → D.LocalMeans v.v u C

theorem local_to_analytic (H : LocalInput) : AnalyticInput := by
  intro g m r δ hm hg odds rl ru dp du first second
  have gp : 0 < g := by omega
  have rp : 0 < r := by linarith
  obtain ⟨v⟩ := short_weight hm rp odds
  obtain ⟨C,hc,U⟩ := H rl ru dp du first second v
  refine ⟨lineEnergy v.v,C,v.pos,v.budget,hc,?_⟩
  intro u hu hu' budget
  refine ⟨weightScale g δ,fun k => correlation δ (g*k),scale_grows gp dp,
    correlation_eventually gp dp,?_⟩
  filter_upwards [coord_small gp dp hu,(depth_grows gp).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 2] with k cut dep hk s a b ha hb
  obtain ⟨w,hw,c,_,sc⟩ := s.lines.screen_exists (2*(g*k)+1)
  let D : Design s.lines a b δ :=
    ⟨w,c,sc,by omega,hk.trans (Nat.le_mul_of_pos_left _ gp),dep,ha,hb,dp,du⟩
  exact D.establish v (U hu hu' budget D (show 2*(g*k) ≤ w by omega) cut.le) rp (by linarith) hu hu'
    (by linarith) cut.le (by omega)

theorem count_from_local (H : LocalInput) : TheoremOne := count_from_moments (local_to_analytic H)
theorem gaps_from_local (H : LocalInput) : Target := reduction (count_from_local H)
end LargeGaps
