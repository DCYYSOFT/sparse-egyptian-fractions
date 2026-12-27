import Explicit.PulseError
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {δ : ℝ} (w : Segment)

theorem fringe_shift (δ c t : ℝ) : (fun x => fringe δ c (t+x)) =
    (Set.Icc (1-c-δ-t) (1-c+δ-t)).indicator (fun _ => (2:ℝ)*10^70) := by
  funext x
  have e : t+x ∈ Set.Icc (1-c-δ) (1-c+δ) ↔ x ∈ Set.Icc (1-c-δ-t) (1-c+δ-t) := by
    simp only [Set.mem_Icc];constructor <;> intro h <;> constructor <;> linarith
  simp only [fringe,Set.indicator,e]

theorem fringe_int (δ c t : ℝ) : IntegrableOn (fun x => fringe δ c (t+x)) (Set.Ioc w.a w.b) := by
  rw [fringe_shift]
  exact (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Icc

theorem fringe_le (d : 0 ≤ δ) (c t : ℝ) :
    (∫ x in Set.Ioc w.a w.b, fringe δ c (t+x)) ≤ 4*10^70*δ := by
  rw [fringe_shift,setIntegral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (measureReal_mono (μ := MeasureTheory.volume) Set.inter_subset_right measure_Icc_lt_top.ne)
    (by norm_num : (0:ℝ) ≤ 2*10^70)).trans ?_
  rw [volume_real_Icc,max_eq_left (by linarith)]
  linarith

theorem fringe_average (d : 0 ≤ δ) {f g : ℝ → ℝ} (a : Regular f) (b : Regular g)
    (v : Segment) (e : ∀ y, |f y-g y| ≤ 10^140*δ + fringe δ v.a y + fringe δ v.b y)
    (t : ℝ) : |w.cont f t - w.cont g t| ≤ 10^211*δ := by

  have i : IntegrableOn (fun _ => 10^140*δ) (Set.Ioc w.a w.b) := integrableOn_const measure_Ioc_lt_top.ne
  have j := fringe_int w δ v.a t
  have k := fringe_int w δ v.b t
  unfold Segment.cont
  rw [← integral_sub (w.integrable a t) (w.integrable b t)]
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
    ((w.integrable a t).sub (w.integrable b t)).abs
    (((i.add j).add k).const_mul ((10:ℝ)^70)) measurableSet_Ioc ?_).trans ?_)
  · intro x m
    have p := w.pos.trans m.1
    simp only [Pi.sub_apply,Pi.add_apply,← sub_div,abs_div,abs_of_pos p]
    have y : 1/x ≤ (10:ℝ)^70 := (div_le_iff₀ p).mpr (by linarith [w.low,m.1])
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul y (e _) (abs_nonneg _) (by positivity)
  · have ij : IntegrableOn (fun x => 10^140*δ + fringe δ v.a (t+x)) (Set.Ioc w.a w.b) := by simpa only [Pi.add_def] using i.add j
    simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add ij k,integral_add i j,setIntegral_const,
      smul_eq_mul,volume_real_Ioc,max_eq_left (sub_nonneg.mpr w.ord)]
    linarith [fringe_le w d v.a t,fringe_le w d v.b t,
      mul_le_mul_of_nonneg_right (show w.b-w.a ≤ 2 by linarith [w.pos,w.high]) d]
end
end Explicit.Products
