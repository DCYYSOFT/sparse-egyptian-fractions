import LargeGaps.SmoothLimit
import LargeGaps.SharpBound
namespace LargeGaps.Design
open Filter
open scoped SchwartzMap Topology
noncomputable section
variable {h m g : ℕ} {L : Lines (Fin h)} {a b δ r t : ℝ}
  (D : Design L a b δ) (e : Order h 2) (v : ShortWeight m g r)

theorem cover_margin (ab : a < b) (ap : 0 < a) {X ε : ℝ} (hx : 0 ≤ X) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < a ∧ ∀ F : WindowCover a b t,
      (∫ x : ℝ, F.ψ x).re/(b-a)*X < X+ε := by
  have ba := sub_pos.mpr ab
  have c : Continuous (fun t : ℝ => (b-a+2*t)/(b-a)*X) := by fun_prop (disch := positivity)
  have lim := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero,add_zero,div_self ba.ne',one_mul] at lim
  have p : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have q : ∀ᶠ t : ℝ in 𝓝[>] 0, t < a := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ap)
  obtain ⟨t,ht,ta,tb⟩ := (p.and (q.and (lim.eventually (gt_mem_nhds (lt_add_of_pos_right X he))))).exists
  refine ⟨t,ht,ta,fun F => lt_of_le_of_lt ?_ tb⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right F.area ba.le) hx

theorem joint_upper (F : WindowCover a b t) (ta : t < a) (hp : 0 < r) (hr : r < 3/11)
    (first : (1+11*r)/4+2*δ < 1) (second : 7*r/2+5*δ/2 < 1) :
    ∃ η K : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, D.jointMean e v.v N ≤ D.allowance e v F.ψ η K N := by
  obtain ⟨η,K,he,hk,w⟩ := D.smooth_error e v F.ψ hp hr first second
  refine ⟨η,K,he,?_⟩
  filter_upwards [D.probability,w,eventually_gt_atTop 0] with N p u hn
  obtain ⟨T,tp,cyc,com⟩ := D.window_cycle F ta hn ⌊(N:ℝ)^r⌋₊
  have q := (Complex.re_le_norm _).trans (u T tp cyc com)
  rw [Complex.sub_re] at q
  have z : K/(N:ℝ)^23 ≤ K := div_le_self hk (one_le_pow₀ (by exact_mod_cast hn))
  apply div_le_div_of_nonneg_right _ p.1.le
  apply (D.sharp_bound e v F hn cyc).trans
  linarith
end
end LargeGaps.Design
