import Explicit.PerronFormula
namespace Explicit.Perron
open MeasureTheory Set Real
noncomputable section
variable {T C : ℝ} {f : ℝ → ℂ}

theorem tail_bound (p : 0 < T) (h : ∀ t : ℝ, T ≤ t → ‖f t‖ ≤ C/t^2) :
    ‖∫ t in Ioi T, f t‖ ≤ C/T := by
  refine (norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt
    (by norm_num : (-2:ℝ) < -1) p).const_mul C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t m
    have a : T ≤ t := (show T < t from m).le
    rw [rpow_neg (p.le.trans a),rpow_two,← div_eq_mul_inv]
    exact h t a
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) p,
      show (-2:ℝ)+1 = -1 by norm_num,rpow_neg p.le,rpow_one]
    exact le_of_eq (by ring)

theorem truncate (p : 0 < T) (a : 0 ≤ C) (h : ∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ C/t^2) :
    ‖∫ t, f t‖ ≤ ‖∫ t in -T..T, f t‖ + 2*(C/T) := by
  by_cases i : Integrable f
  swap
  · rw [integral_undef i,norm_zero];positivity
  have u : -T ≤ T := by linarith
  have e : Iic (-T) ∪ Ioc (-T) T = Iic T := by ext; simp;grind
  have d : Disjoint (Iic (-T)) (Ioc (-T) T) := disjoint_left.mpr fun _ v w => w.1.not_ge v
  have j := setIntegral_union d measurableSet_Ioc i.integrableOn i.integrableOn
  rw [e] at j
  have r := tail_bound p (f := f) (C := C) (fun t m => h t (m.trans (le_abs_self t)))
  have l : ‖∫ t in Iic (-T), f t‖ ≤ C/T := by
    rw [← integral_comp_neg_Ioi T f]
    apply tail_bound p
    intro t m
    simpa using h (-t) (by rw [abs_neg];exact m.trans (le_abs_self t))
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := T) i.integrableOn i.integrableOn,
    j,intervalIntegral.integral_of_le u]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add l le_rfl)) r).trans (le_of_eq (by ring)))
end
end Explicit.Perron
