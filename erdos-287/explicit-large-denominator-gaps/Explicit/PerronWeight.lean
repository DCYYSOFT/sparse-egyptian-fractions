import Explicit.UniformCorridor
import Mathlib.Analysis.Fourier.Inversion
namespace Explicit.Perron
open Real MeasureTheory Set
noncomputable section
variable {η : ℝ} {s : ℂ}

def taper (η x : ℝ) := max (η-max 0 x) 0
def edge (s : ℂ) (x y : ℝ) := if x < y then Complex.exp (s*x) else 0
def packet (η : ℝ) (s : ℂ) (x : ℝ) := (taper η x:ℂ) * Complex.exp (s*x)
def kernel (η : ℝ) (s : ℂ) := (Complex.exp (s*η)-1)/s^2

theorem edge_y (s : ℂ) (x η : ℝ) : (∫ y in Ioc 0 η, edge s x y) = packet η s x := by
  have e : edge s x = (Ioi x).indicator (fun _ => Complex.exp (s*x)) := by
    funext y; simp [edge,Set.indicator,Set.mem_Ioi]
  rw [e,setIntegral_indicator measurableSet_Ioi,show Ioc 0 η ∩ Ioi x = Ioc (max 0 x) η by
    ext; simp,setIntegral_const,volume_real_Ioc,Complex.real_smul]
  rfl

theorem edge_x (h : 0 < s.re) (y : ℝ) :
    (∫ x, edge s x y) = Complex.exp (s*y)/s := by
  have e : (fun x => edge s x y) = (Iio y).indicator (fun x => Complex.exp (s*x)) := by
    funext x; rfl
  rw [e,integral_indicator measurableSet_Iio,setIntegral_congr_set Iio_ae_eq_Iic]
  exact integral_exp_mul_complex_Iic h y

theorem edge_int (h : 0 < s.re) (η : ℝ) :
    Integrable (Function.uncurry (edge s)) (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Ioc 0 η))) := by
  have e := (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic h η)
  have g := e.comp_fst (MeasureTheory.volume.restrict (Ioc 0 η))
  refine g.mono ?_ ?_
  · unfold Function.uncurry edge
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z t
    change z.2 ∈ Ioc 0 η at t
    simp only [Function.uncurry,edge]
    split
    next h => rw [indicator_of_mem (show z.1 ∈ Iic η from h.le.trans t.2)]
    next => rw [norm_zero];exact norm_nonneg _

theorem packet_int (h : 0 < s.re) (η : ℝ) : Integrable (packet η s) := by
  rw [show packet η s = fun x => ∫ y in Ioc 0 η, edge s x y from funext fun x => (edge_y s x η).symm]
  exact (edge_int h η).integral_prod_left
end
end Explicit.Perron
