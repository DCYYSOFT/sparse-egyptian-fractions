import Explicit.BoxDisc
namespace Explicit.Distribution
open Real Metric
noncomputable section
variable {B : ℝ} {c z : ℂ}

theorem regular_near (h : ‖z-1‖ ≤ 1/10) : regularZeta z ≠ 0 := by
  have v := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  rw [Complex.sub_re,Complex.one_re] at v
  have i : 1/8 < z.re := by linarith
  rw [regular_formula i]
  apply mul_ne_zero (by intro g;rw [g,Complex.zero_re] at i;norm_num at i)
  apply sub_ne_zero.mpr
  intro g
  have p := congrArg norm g
  rw [norm_one,norm_mul] at p
  nlinarith [transform_norm fraction_le i,norm_nonneg (z-1),norm_nonneg (transform fraction z)]

theorem zeta_disc (a : Center B c) : LocalDisc regularZeta c (30*B) where
  diff := regular_diff.differentiableOn
  bound z h := by
    obtain ⟨i,j⟩ := a.region h
    have g := transform_norm fraction_le i
    have r := exp_le_exp.mpr (by linarith [a.large] : 6*B ≤ 8*B)
    apply a.cost _ (zeta_center a.axis)
    rw [regular_formula i,norm_mul]
    refine mul_le_mul (by linarith) ?_ (norm_nonneg _) (exp_pos _).le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul]
    have t := norm_sub_le z 1
    rw [norm_one] at t
    nlinarith [norm_nonneg (z-1),norm_nonneg z]
  right _ _ t := regular_nonzero t

def atHeight (σ t : ℝ) : ℂ := σ + t * Complex.I
@[simp] theorem axis_height (σ t : ℝ) : (atHeight σ t).re = σ := by simp [atHeight]
@[simp] theorem im_height (σ t : ℝ) : (atHeight σ t).im = t := by simp [atHeight]
theorem height_distance (σ τ t : ℝ) : dist (atHeight σ t) (atHeight τ t) = |σ-τ| := by
  rw [dist_eq_norm,atHeight,atHeight,add_sub_add_right_eq_sub,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

theorem height_center (u : 1000 ≤ B) {t : ℝ} (v : |t| ≤ 4*exp (4*B)) :
    Center B (atHeight 2 t) := by
  refine ⟨u,axis_height _ _,?_⟩
  have g := norm_add_le ((↑(2:ℝ)):ℂ) ((t:ℂ)*Complex.I)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2),Complex.norm_real,Real.norm_eq_abs] at g
  rw [show 6*B = 4*B+2*B by ring,exp_add]
  unfold atHeight
  nlinarith [add_one_le_exp (4*B),add_one_le_exp (2*B),exp_pos (4*B)]
end
end Explicit.Distribution
