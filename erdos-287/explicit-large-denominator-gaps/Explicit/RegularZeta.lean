import Explicit.CenterValue
namespace Explicit.Distribution
open Filter MeasureTheory
open scoped Topology
noncomputable section
variable {s : ℂ}

def regularZeta := Function.update (fun z : ℂ => (z-1)*riemannZeta z) 1 1

theorem regular_eq (h : s ≠ 1) : regularZeta =ᶠ[𝓝 s] fun z => (z-1)*riemannZeta z := by
  filter_upwards [eventually_ne_nhds h] with z t
  exact Function.update_of_ne t _ _

theorem regular_diff : Differentiable ℂ regularZeta := by
  rw [← differentiableOn_univ,← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (show Set.univ ∈ 𝓝 (1:ℂ) from univ_mem)]
  refine ⟨?_,continuousAt_update_same.mpr riemannZeta_residue_one⟩
  intro z h
  have v : z ≠ 1 := h.2
  exact (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta v)).congr_of_eventuallyEq
    (regular_eq v)).differentiableWithinAt

def fraction (t : ℝ) : ℂ := (t:ℂ) - ⌊t⌋₊
theorem fraction_le (t : ℝ) (u : 1 < t) : ‖fraction t‖ ≤ 1 := by
  have p := zero_lt_one.trans u
  rw [fraction,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le p.le))]
  linarith [Nat.lt_floor_add_one t]

theorem regular_formula (u : 1/8 < s.re) :
    regularZeta s = s * (1-(s-1)*transform fraction s) := by
  apply continue_half (f := regularZeta) (g := fun z => z*(1-(z-1)*transform fraction z))
    (fun z _ => regular_diff z) _ _ u
  · intro z h
    have d := transform_diff (by unfold fraction;fun_prop) fraction_le h
    exact differentiableAt_id.mul (differentiableAt_const _ |>.sub
      ((differentiableAt_id.sub_const 1).mul d))
  · intro z h
    have t : z ≠ 1 := by rintro rfl;simp at h
    rw [(regular_eq t).self_of_nhds]; dsimp only; rw [zeta_split h]
    change (z-1)*(z*((z-1)⁻¹-transform fraction z)) = _
    have := sub_ne_zero.mpr t
    field_simp

theorem regular_log (h : s ≠ 1) (u : riemannZeta s ≠ 0) :
    logDeriv regularZeta s = 1/(s-1) + logDeriv riemannZeta s := by
  have t : HasDerivAt (fun z : ℂ => z-1) 1 s := (hasDerivAt_id' s).sub_const 1
  rw [(logDeriv_congr_nhds (regular_eq h)).self_of_nhds]
  exact (logDeriv_mul (f := fun z => z-1) s (sub_ne_zero.mpr h) u t.differentiableAt
    (differentiableAt_riemannZeta h)).trans (by rw [logDeriv_apply _ s,t.deriv])
end
end Explicit.Distribution
