import LargeGaps.MeanLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
namespace LargeGaps
open MeasureTheory Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

def orthant (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Ioi (0:ℝ))

instance orthant_sigma (ι : Type*) [Fintype ι] : SigmaFinite (orthant ι) := by
  unfold orthant
  infer_instance

def laplace (x : ι → ℂ) (r : ι → ℝ) :=
  ∏ i, (-x i * Complex.exp (-x i * r i))

theorem laplace_scalar {x y : ℂ} (hx : 1 ≤ x.re) (hy : 1 ≤ y.re) :
    (∫ r : ℝ in Set.Ioi 0, (-x * Complex.exp (-x*r)) * (-y * Complex.exp (-y*r))) =
      x*y/(x+y) := by
  have h : (-(x+y)).re < 0 := by rw [Complex.neg_re,Complex.add_re]; linarith
  have u (r : ℝ) : (-x * Complex.exp (-x*r)) * (-y * Complex.exp (-y*r)) =
      x*y*Complex.exp (-(x+y)*r) := by
    rw [mul_mul_mul_comm,neg_mul_neg,← Complex.exp_add,← add_mul,← neg_add]
  simp_rw [u]
  rw [integral_const_mul,integral_exp_mul_complex_Ioi h]
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,
    ← mul_div_assoc,mul_one]

theorem laplace_product {x y : ι → ℂ} (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re) :
    (∫ r, laplace x r * laplace y r ∂orthant ι) =
      ∏ i, x i*y i/(x i+y i) := by
  unfold orthant laplace
  simp_rw [← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
    (fun i r => (-x i * Complex.exp (-x i*r)) * (-y i * Complex.exp (-y i*r)))]
  exact prod_congr rfl (fun i _ => laplace_scalar (hx i) (hy i))
end
end LargeGaps
