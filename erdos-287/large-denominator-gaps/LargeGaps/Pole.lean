import Mathlib.NumberTheory.LSeries.RiemannZeta
namespace LargeGaps
open Filter
open scoped Topology
noncomputable section

def shifted (z : ℂ) (t : ℝ) := 1+(t:ℂ)*z
def pole (z : ℂ) (t : ℝ) := (t:ℂ)*riemannZeta (shifted z t)

theorem pole_limit {z : ℂ} (hz : z ≠ 0) :
    Tendsto (pole z) (𝓝[>] (0:ℝ)) (𝓝 z⁻¹) := by
  have near : Tendsto (shifted z) (𝓝[>] (0:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have c : Continuous (shifted z) := by unfold shifted; fun_prop
      simpa [shifted] using (c.continuousAt (x := 0)).continuousWithinAt
        (s := Set.Ioi (0:ℝ)) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have pos : 0 < t := ht
      simpa [shifted] using mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') hz
  have h := (riemannZeta_residue_one.comp near).div_const z
  rw [one_div] at h
  apply h.congr'
  filter_upwards with t
  simp only [Function.comp_apply,shifted,pole,add_sub_cancel_left]
  field_simp

def zetaPair (x y : ℂ) (t : ℝ) := pole (x+y) t / (pole x t * pole y t)

theorem pair_limit {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y ≠ 0) :
    Tendsto (zetaPair x y) (𝓝[>] (0:ℝ)) (𝓝 (x*y/(x+y))) := by
  have h := (pole_limit hs).div ((pole_limit hx).mul (pole_limit hy))
    (mul_ne_zero (inv_ne_zero hx) (inv_ne_zero hy))
  rwa [show (x+y)⁻¹/(x⁻¹*y⁻¹) = x*y/(x+y) by field_simp] at h
end
end LargeGaps
