import Explicit.Kernel
namespace Explicit
open Finset
noncomputable section
variable {Ω : Type*}
namespace Probability
variable (P : Probability Ω)

def cov (X Y : Ω → ℝ) := P.avg (fun n => X n * Y n) - P.avg X * P.avg Y

theorem centered_right (X Y : Ω → ℝ) :
    P.avg (fun n => X n * P.center Y n) = P.cov X Y := by
  simp only [center,mul_sub,P.sub,cov]
  rw [show P.avg (fun n => X n * P.avg Y) = P.avg X * P.avg Y by
    simp only [avg,← mul_assoc,← sum_mul]]

theorem centered_left (X Y : Ω → ℝ) :
    P.cov (P.center X) Y = P.cov X Y := by
  rw [← P.centered_right,← P.centered_right X]
  simp only [show P.center X = fun n => X n - P.avg X from rfl,sub_mul,P.sub,P.scale]
  have a : P.avg (P.center Y) = 0 := by unfold center; rw [P.sub,P.const,sub_self]
  rw [a,mul_zero,sub_zero]

theorem moments_sum (X Y : Ω → Vertex → ℝ) (j : Freq) :
    P.covariance X Y j = (∑ x, ∑ y, wave j x y *
      P.cov (fun n => X n x) (fun n => Y n y))/676 := by
  simp only [covariance,P.centered_eq,wave_expansion,div_eq_inv_mul]
  rw [P.scale,P.swap]
  simp_rw [P.swap,P.scale,P.centered_right]

theorem variance_sum (Y : Ω → Vertex → ℝ) (j : Freq) :
    P.avg (fun n => ‖P.centeredHat Y n j‖^2) = (∑ x, ∑ y, wave j x y *
      P.cov (fun n => Y n x) (fun n => Y n y))/676 := by
  simp only [← corr_self,P.centered_eq,wave_expansion,div_eq_inv_mul]
  rw [P.scale,P.swap]
  simp_rw [P.swap,P.scale,P.centered_right,P.centered_left]
end Probability
end
end Explicit
