import Explicit.SieveParseval
namespace Explicit.SieveBound
open LargeGaps Finset DirichletCharacter
open scoped ComplexConjugate Classical
noncomputable section
variable {q : ℕ} [NeZero q]

theorem wave_mod (n : ℕ) (a : ZMod q) :
    wave n (a.val / (q:ℝ)) = ZMod.stdAddChar ((n:ZMod q)*a) := by
  have e : ((↑(n*a.val) : ZMod q)) = (n:ZMod q)*a := by rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [← e,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,wave,freq]
  push_cast
  congr 1
  ring

theorem gauss_wave (χ : DirichletCharacter ℂ q) (h : χ.IsPrimitive) (n : ℕ) :
    (∑ a : ZMod q, wave n (a.val / (q:ℝ)) * χ⁻¹ a) =
      χ (n:ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have w := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar h.inv (n:ZMod q)
  rw [inv_inv,gaussSum] at w
  rw [← w]
  exact sum_congr rfl fun a _ => by rw [wave_mod,AddChar.mulShift_apply,mul_comm]

theorem gauss_trig (χ : DirichletCharacter ℂ q) (h : χ.IsPrimitive) (S : Finset ℕ)
    (z : ℕ → ℂ) :
    (∑ a : ZMod q, trig S z (a.val / (q:ℝ)) * χ⁻¹ a) =
      (∑ n ∈ S, z n * χ (n:ZMod q)) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  simp only [trig,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  simp only [mul_assoc,← mul_sum,gauss_wave χ h]

theorem inv_orth {χ ψ : DirichletCharacter ℂ q} (d : χ ≠ ψ) :
    ∑ a : ZMod q, χ⁻¹ a * conj (ψ⁻¹ a) = 0 := by
  have u : χ⁻¹ * ψ ≠ 1 := fun e => d (inv_mul_eq_one.mp e)
  rw [← MulChar.sum_eq_zero_of_ne_one u]
  refine sum_congr rfl fun a _ => ?_
  rw [MulChar.mul_apply]
  change χ⁻¹ a * star (ψ⁻¹ a) = _
  rw [MulChar.star_apply',inv_inv]
end
end Explicit.SieveBound
