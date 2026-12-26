import LargeGaps.RouteConfig
import LargeGaps.PathMass
import LargeGaps.WeightedNorm
namespace LargeGaps.Design
open Finset Filter Route
open scoped SchwartzMap
noncomputable section
variable {h m g : ℕ} {L : Lines (Fin h)} {a b δ r : ℝ}
  (D : Design L a b δ) (e : Order h 2) (v : ShortWeight m g r)

def smoothSum (ψ : 𝓢(ℝ,ℂ)) (N T : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 T, (L.selected D.w D.c (D.augment e v.v) N n:ℂ) * ψ ((n:ℝ)/N)

theorem smooth_error (ψ : 𝓢(ℝ,ℂ)) (hp : 0 < r) (hr : r < 3/11)
    (first : (1+11*r)/4+2*δ < 1) (second : 7*r/2+5*δ/2 < 1) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ T : ℕ, 0 < T → inCycle ψ N T → D.common N ⌊(N:ℝ)^r⌋₊ T →
        ‖D.smoothSum e v ψ N T - D.smoothMain e v ψ N‖ ≤ 2*(N:ℝ)^(1-η)+K/(N:ℝ)^23 := by
  obtain ⟨η,K,he,hk,ub⟩ := total_error (α := Unit) ψ hp (by linarith) first second
  refine ⟨η,K,he,hk,?_⟩
  filter_upwards [ub,D.path_mass he,D.path_mass (by norm_num : (0:ℝ)<1),
    D.route_config e v ψ hr he,eventually_gt_atTop 1] with N u s t cfg hn T tp cyc com
  have n : (1:ℝ) ≤ N := by exact_mod_cast hn.le
  have rough : D.pathMass N ≤ (N:ℝ)^2 := t.trans (by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith [D.upper]))
  have nn : 0 ≤ D.pathMass N := sum_nonneg fun _ _ => abs_nonneg _
  rw [smoothSum,D.response_sum e v hn T (fun n => ψ ((n:ℝ)/N)),
    D.response_main e v ψ hn hr tp com,← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply weighted_norm (D.mass N) _ (by positivity)
  intro f nz
  obtain ⟨C,c⟩ := cfg f nz
  rw [← c T tp cyc com]
  simpa only [sum_singleton] using! u {()} (fun _ => D.pathMass N) (fun _ => C)
    (fun _ _ => nn) (by simpa using s) (by simpa using rough)
end
end LargeGaps.Design
