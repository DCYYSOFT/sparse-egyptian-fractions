import LargeGaps.Positive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace LargeGaps
open Filter Finset
open scoped Topology
noncomputable section
variable {ι : Type*} {w : ℕ}

def pWave (p : ℕ) (z : ℂ) (t : ℝ) := (p:ℂ)^(-(t:ℂ)*z)
def phases (x : ι → ℂ) (t : ℝ) (p : Above w) (i : ι) := pWave p.val (x i) t

theorem pWave_limit {p : ℕ} (hp : 0 < p) (z : ℂ) :
    Tendsto (pWave p z) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have c : Continuous (pWave p z) :=
    (continuous_const_cpow' pn).comp (show Continuous (fun t : ℝ => -(t:ℂ)*z) by fun_prop)
  simpa [pWave] using (c.continuousAt (x := 0)).continuousWithinAt
    (s := Set.Ioi (0:ℝ)) |>.tendsto

theorem pWave_bound {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖pWave p z t‖ ≤ 1 := by
  rw [pWave,Complex.norm_natCast_cpow_of_pos hp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hp) (neg_nonpos.mpr (mul_nonneg ht hz))

theorem wave_limit (s : Finset ι) {e : ℝ} (he : |e| ≤ 1)
    (x y : ι → ℂ) (hx : ∀ i ∈ s, 0 ≤ (x i).re) (hy : ∀ i ∈ s, 0 ≤ (y i).re) :
    Tendsto (fun t => ∏' p : Above w, factor s e (phases x t) (phases y t) p)
      (𝓝[>] (0:ℝ)) (𝓝 (∏' p : Above w, (density s.card e p:ℂ))) := by
  simp_rw [← local_at_one s he]
  apply factor_limit s he (phases x) (phases y)
  · exact fun p i _ => pWave_limit p.property.1.pos _
  · exact fun p i _ => pWave_limit p.property.1.pos _
  · filter_upwards [self_mem_nhdsWithin] with t ht p i hi
    have tp : 0 < t := ht
    exact ⟨pWave_bound p.property.1.pos (hx i hi) tp.le,pWave_bound p.property.1.pos (hy i hi) tp.le⟩
end
end LargeGaps
