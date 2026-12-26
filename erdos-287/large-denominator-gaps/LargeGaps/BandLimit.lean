import LargeGaps.BandOrder
namespace LargeGaps.Design
open Filter
open scoped Topology
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)

set_option maxHeartbeats 900000 in
theorem scaled_limit (i : Fin h) (hw : 12*(h-1) ≤ D.w) (hs : δ ≤ 1/1000) :
    Tendsto (D.scaledLog i) atTop (𝓝 (D.factorLimit * (L.A i*b-L.A i*a))) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  let x := (L.A i:ℝ)*a
  let y := (L.A i:ℝ)*b
  have xp : 0 < x := mul_pos (by exact_mod_cast L.pos i) D.left
  have xy : x < y := mul_lt_mul_of_pos_left D.room (by exact_mod_cast L.pos i)
  have yp := xp.trans xy
  have fp := D.factor_pos
  obtain ⟨t,tp,ht⟩ := exists_between (show 0 < min x (min ((y-x)/4) (ε/(4*D.factorLimit)))
    by have := sub_pos.mpr xy; positivity)
  obtain ⟨tx,ty,te⟩ := show t < x ∧ t < (y-x)/4 ∧ t < ε/(4*D.factorLimit) by
    simpa only [lt_min_iff] using ht
  have sm := (lt_div_iff₀ (by positivity : (0:ℝ) < 4*D.factorLimit)).mp te
  obtain ⟨R,r⟩ := exists_nat_gt (max b (y+2*t))
  have br := (le_max_left _ _).trans r.le
  have yr := (le_max_right _ _).trans r.le
  have rp : 0 < R := by exact_mod_cast (show (0:ℝ) < R by linarith)
  have l : 0 < x-t := by linarith
  have lu : x-t < x-t/2 := by linarith
  have uv : x-t/2 < y+t/2 := by linarith
  have vr : y+t/2 < y+t := by linarith
  let F := makeBand l lu uv vr
  have yr' : y+t ≤ R := by linarith
  have o := D.outer_order i F l lu uv vr br yr' (show x-t/2 < x by linarith) (show y < y+t/2 by linarith)
  have ol := D.compare_limit i F.ψ rp (F.range l rp yr') hw hs l
    (lu.trans (uv.trans vr)) (show 0 < y+t by linarith) xp
  have g : 0 < x+t := by linarith
  have gu : x+t < x+2*t := by linarith
  have gw : x+2*t < y-2*t := by linarith
  have gr : y-2*t < y-t := by linarith
  let G := makeBand g gu gw gr
  have yr'' : y-t ≤ R := by linarith
  have j := D.inner_order i G g gu gw gr br yr'' (show x < x+t by linarith) (show y-t < y by linarith)
  have jl := D.compare_limit i G.ψ rp (G.range g rp yr'') hw hs (g.trans gu) gw (g.trans gu) yp
  have high : D.factorLimit*(y+t-(x-t)) < D.factorLimit*(y-x)+ε := by nlinarith
  have low : D.factorLimit*(y-x)-ε < D.factorLimit*(y-2*t-(x+2*t)) := by nlinarith
  filter_upwards [o,j,ol.eventually (gt_mem_nhds high),jl.eventually (lt_mem_nhds low)]
    with N u v m n
  rw [Real.dist_eq,abs_lt]
  have a1 := u.trans_lt m
  have a2 := n.trans_le v
  change -ε < D.scaledLog i N - D.factorLimit*(y-x) ∧ D.scaledLog i N - D.factorLimit*(y-x) < ε
  constructor <;> linarith only [a1,a2]
end
end LargeGaps.Design
