import Explicit.HitClass
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p B : ℕ} (D : Design k H p) (l : 1940400 ≤ Real.log H) (N : ℕ)
def pairCoeff (f : D.poolAt B → Pick (Label k)) :=
  realCoeff (D.tailIntegral l) (Real.log N)⁻¹ (side (underlying _) f false) *
  realCoeff (D.tailIntegral l) (Real.log N)⁻¹ (side (underlying _) f true)
def ceiling := (D.window N).sup fun n => univ.sup (D.F n)

open scoped Classical in
theorem expanded (h : D.ceiling N ≤ B) (G : ℕ → ℝ) :
    (D.weights l N).raw G =
      ∑ f : D.poolAt B → Pick (Label k), D.pairCoeff l N f *
        ∑ n ∈ D.grid N, if hits (D.reduced n) (D.poolAt B) f then G n else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro n a
  have e : ∀ i, D.F n i ≤ B := fun i =>
    (le_sup (f := D.F n) (mem_univ i)).trans ((le_sup
      (f := fun n => univ.sup (D.F n)) (mem_filter.mp a).1).trans h)
  change (D.sieveSum l N n)^2 * G n = _
  rw [D.sieve_eq,sieve_square (D.isolation e),sum_mul]
  simp only [pairCoeff,ite_mul,mul_ite,zero_mul,mul_zero]

theorem mass_error (h : D.ceiling N ≤ B) :
    |(D.weights l N).mass - D.width*N/D.modulus *
      signedMean false (D.poolAt B) (D.tailIntegral l) (Real.log N)⁻¹| ≤
      2 * ∑ f : D.poolAt B → Pick (Label k), |D.pairCoeff l N f| := by
  classical
  have e : (D.weights l N).mass = (D.weights l N).raw (fun _ => 1) := by
    simp [Weights.mass,Weights.raw]
  rw [e,D.expanded l N h,signedMean,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro f _
  let q := jointMod (underlying (D.poolAt B)) f
  have eq : D.width*N/D.modulus * ((denom false q:ℝ)⁻¹ * D.pairCoeff l N f) =
      D.pairCoeff l N f * (D.width*N/(D.modulus*q:ℕ)) := by
    simp only [denom,Bool.false_eq_true,ite_false,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  erw [eq,← mul_sub,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (D.grid_count f N) (abs_nonneg _)
end
end Explicit.Design
