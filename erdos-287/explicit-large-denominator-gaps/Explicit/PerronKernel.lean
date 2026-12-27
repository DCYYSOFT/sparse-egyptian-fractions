import Explicit.PerronWeight
namespace Explicit.Perron
open Real MeasureTheory Set FourierTransform Distribution
noncomputable section
variable {η c : ℝ} {s : ℂ}

theorem packet_integral (h : 0 < s.re) (u : 0 ≤ η) :
    (∫ x, packet η s x) = kernel η s := by
  have e := integral_integral_swap (edge_int h η)
  simp_rw [edge_y,edge_x h] at e
  rw [e,integral_div]
  have v : Iic (0:ℝ) ∪ Ioc 0 η = Iic η := by ext; simp; constructor <;> intro <;> grind
  have d : Disjoint (Iic (0:ℝ)) (Ioc 0 η) := disjoint_left.mpr fun _ a b => b.1.not_ge a
  have i := setIntegral_union d measurableSet_Ioc (integrableOn_exp_mul_complex_Iic h 0)
    ((integrableOn_exp_mul_complex_Iic h η).mono_set Ioc_subset_Iic_self)
  rw [v,integral_exp_mul_complex_Iic h,integral_exp_mul_complex_Iic h,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero] at i
  rw [eq_sub_iff_add_eq'.mpr i.symm,kernel]
  ring

theorem packet_fourier (h : 0 < c) (u : 0 ≤ η) (v : ℝ) :
    𝓕 (packet η c) v = kernel η (atHeight c (-2*π*v)) := by
  rw [Real.fourier_real_eq_integral_exp_smul,← packet_integral (by simpa using h) u]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,packet,packet,mul_left_comm,← Complex.exp_add]
  unfold atHeight
  push_cast
  ring_nf

theorem packet_cont (η : ℝ) (s : ℂ) : Continuous (packet η s) := by
  unfold packet taper
  fun_prop
end
end Explicit.Perron
