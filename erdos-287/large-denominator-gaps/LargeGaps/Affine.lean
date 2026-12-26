import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
namespace LargeGaps

theorem affine_class (A R d : ℕ) [NeZero (A*R)] (B n₀ : ℤ)
    (u : (ZMod (A*R))ˣ) (hu : (u : ZMod (A*R)) = d)
    (j : ZMod (A*R)) (hj : j = ((u⁻¹ : (ZMod (A*R))ˣ) : ZMod (A*R)) * (A*n₀+B)) :
    ∃ x : ℤ, (A:ℤ)*x+B = d*(j.val:ℤ) ∧
      ∀ n : ℤ, ((R:ℤ) ∣ n-n₀ ∧ (d:ℤ) ∣ A*n+B) ↔ ∃ t : ℤ, x+R*d*t = n := by
  have h : ((A*n₀+B : ℤ) : ZMod (A*R)) = ((d*(j.val:ℤ) : ℤ) : ZMod (A*R)) := by
    push_cast
    rw [ZMod.natCast_zmod_val,hj,← hu,Units.mul_inv_cancel_left]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  push_cast at hk
  let x := n₀+R*k
  have ex : (A:ℤ)*x+B = d*(j.val:ℤ) := by unfold x; linear_combination -hk
  refine ⟨x,ex,fun n => ⟨?_,?_⟩⟩
  · rintro ⟨⟨v,hv⟩,z,hz⟩
    have ez : ((z:ℤ) : ZMod (A*R)) = j := by
      apply u.isUnit.mul_right_inj.mp
      rw [hu,← Int.cast_natCast,← Int.cast_mul,← hz,← ZMod.natCast_zmod_val j,
        ← Int.cast_natCast (j.val),← Int.cast_mul]
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
      refine ⟨k-v,?_⟩
      push_cast
      linear_combination hk - (A:ℤ)*hv
    obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (j.val:ℤ) z (A*R)).mp
      (by rw [Int.cast_natCast,ZMod.natCast_zmod_val,ez])
    push_cast at ht
    refine ⟨t,?_⟩
    have hA : (A:ℤ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul (NeZero.ne (A*R))
    apply mul_left_cancel₀ hA
    linear_combination ex - hz - (d:ℤ)*ht
  · rintro ⟨t,rfl⟩
    exact ⟨⟨k+d*t,by unfold x; ring⟩,⟨j.val+(A:ℤ)*R*t,by linear_combination ex⟩⟩
end LargeGaps
