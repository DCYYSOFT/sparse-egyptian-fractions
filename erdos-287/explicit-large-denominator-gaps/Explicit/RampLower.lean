import Explicit.SquareMass
namespace Explicit.Distribution
open Finset Real DirichletCharacter
noncomputable section
variable {q R X : ℕ} {χ : DirichletCharacter ℂ q}
def valueRe (χ : DirichletCharacter ℂ q) (n : ℕ) := (χ (n:ZMod q)).re

theorem ramp_lower (v : χ^2 = 1) (h : 0 < X) (a : 2*R^2 ≤ X) :
    (R:ℝ)/2 ≤ ∑ d ∈ Ioc 0 X, (X/(2*(d:ℝ))+residual X d)*valueRe χ d := by
  have e : (R:ℝ)/2 = ∑ _i ∈ Ioc 0 R, (1:ℝ)/2 := by simp;ring
  have t := ramp_exchange X (valueRe χ)
  rw [sum_congr rfl (fun d hd => congrArg (· * valueRe χ d)
    (ramp_eval h (mem_Ioc.mp hd).1))] at t
  rw [e,← t]
  unfold valueRe
  simp_rw [← divisor_re]
  apply sum_le_sum_of_injOn (fun n : ℕ => n^2)
  · intro n _ m _ u
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) u
  · intro b u
    obtain ⟨n,t,rfl⟩ := mem_image.mp u
    obtain ⟨j,k⟩ := mem_Ioc.mp t
    exact mem_Ioc.mpr ⟨by positivity,by nlinarith⟩
  · intro n m
    obtain ⟨j,k⟩ := mem_Ioc.mp m
    have c : 1 ≤ (χ.zetaMul (n^2)).re := (Complex.le_def.mp (square_large v j)).1
    have b : 2*((n^2:ℕ):ℝ) ≤ X := by exact_mod_cast (show 2*n^2 ≤ X by nlinarith)
    have g : 1/2 ≤ rampWeight X (n^2) := by
      unfold rampWeight
      rw [le_sub_comm,div_le_iff₀ (by positivity)]
      linarith
    exact g.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 1/2).trans g) c)
  · intro b m _
    refine mul_nonneg ?_ (Complex.nonneg_iff.mp (zetaMul_nonneg v b)).1
    exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < X)).mpr
      (Nat.cast_le.mpr (mem_Ioc.mp m).2))
end
end Explicit.Distribution
