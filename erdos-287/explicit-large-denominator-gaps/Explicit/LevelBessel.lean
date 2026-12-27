import Explicit.CharacterWave
namespace Explicit.SieveBound
open LargeGaps Finset DirichletCharacter
open scoped ComplexConjugate Classical
noncomputable section
variable {q : ℕ} [NeZero q]

theorem level_bessel (J : Finset (DirichletCharacter ℂ q))
    (F : ZMod q → ℂ) :
    ∑ χ ∈ J, ‖∑ a : ZMod q, F a * χ⁻¹ a‖^2 ≤
      (q:ℝ) * ∑ a : ZMod q, ‖F a‖^2 := by
  let U := fun (χ : DirichletCharacter ℂ q) (a : ZMod q) => χ⁻¹ a
  let w := fun (_ : ZMod q) => (1:ℝ)
  have diag (χ : DirichletCharacter ℂ q) (_ : χ ∈ J) :
      ‖gramEntry univ w U χ χ‖ ≤ (q:ℝ) := by
    simp only [gramEntry,w,U,Complex.ofReal_one,one_mul]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_)
    · intro a _
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ⁻¹.norm_le_one a)).trans (χ⁻¹.norm_le_one a)
    · simp [ZMod.card]
  have off (χ : DirichletCharacter ℂ q) (_ : χ ∈ J)
      (ψ : DirichletCharacter ℂ q) (_ : ψ ∈ J) (v : χ ≠ ψ) :
      ‖gramEntry univ w U χ ψ‖ ≤ 0 := by
    simp only [gramEntry,w,U,Complex.ofReal_one,one_mul,inv_orth v,norm_zero,le_refl]
  simpa only [w,U,Complex.ofReal_one,one_mul,mul_zero,add_zero] using
    weighted_bessel J univ w U (Nat.cast_nonneg q) le_rfl (fun _ _ => zero_le_one) diag off F

theorem level_sum (J : Finset (DirichletCharacter ℂ q)) (v : ∀ χ ∈ J, χ.IsPrimitive)
    (S : Finset ℕ) (z : ℕ → ℂ) :
    ∑ χ ∈ J, ‖∑ n ∈ S, z n * χ (n:ZMod q)‖^2 ≤
      ∑ a : ZMod q with IsUnit a, ‖trig S z (a.val / (q:ℝ))‖^2 := by
  let F := fun a : ZMod q => if IsUnit a then trig S z (a.val / (q:ℝ)) else 0
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by exact_mod_cast NeZero.pos q)
  refine le_trans (le_of_eq ?_) ((level_bessel J F).trans_eq ?_)
  · rw [mul_sum]
    refine sum_congr rfl fun χ t => ?_
    have e (a : ZMod q) : F a * χ⁻¹ a = trig S z (a.val / (q:ℝ)) * χ⁻¹ a := by
      by_cases g : IsUnit a
      · simp [F,g]
      · simp [F,g,MulChar.map_nonunit _ g]
    simp only [e,gauss_trig χ (v χ t),norm_mul,mul_pow,norm_gaussSum_stdAddChar (v χ t).inv,
      Real.sq_sqrt (Nat.cast_nonneg q)]
    ring
  · rw [sum_filter]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    by_cases g : IsUnit a <;> simp [F,g]
end
end Explicit.SieveBound
