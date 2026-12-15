/- DCYYSOFT · 2026 -/
import R61Finite
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace R61Finite

-- For two roots, x ≤ y also gives y ≤ x by comparing xy·x⁴ and xy·y⁴.
private theorem root_rev {x y : ℝ} (hx : Root x) (hy : Root y) (h : x ≤ y) : y ≤ x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx.1
  have hy0 : 0 < y := lt_trans zero_lt_one hy.1
  have step : y * x ^ 5 ≤ x * y ^ 5 := by
    calc
      _ = x * y * x ^ 4 := by ring
      _ ≤ x * y * y ^ 4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx0.le h 4) (mul_nonneg hx0.le hy0.le)
      _ = _ := by ring
  rw [hx.2, hy.2] at step
  linarith

theorem rootsExist : RootsExist := by
  constructor
  · let f : ℝ → ℝ := fun x => x ^ 5 - x - 1
    have hcont : Continuous f := ((continuous_pow 5).sub continuous_id).sub continuous_const
    have target : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by
      constructor <;> norm_num [f]
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      hcont.continuousOn target
    change x ^ 5 - x - 1 = 0 at he
    have hx1 : 1 < x := by
      refine lt_of_le_of_ne hx.1 ?_
      rintro rfl
      norm_num at he
    have hroot : Root x := ⟨hx1, by linarith⟩
    refine ⟨x, hroot, ?_⟩
    intro y hy
    rcases le_total y x with h | h
    · exact le_antisymm h (root_rev hy hroot h)
    · exact le_antisymm (root_rev hroot hy h) h
  · intro q u hq hu
    have target : u ∈ Set.Icc ((1 : ℝ) ^ q) (u ^ q) :=
      ⟨by simpa only [one_pow] using hu.1.le, le_self_pow₀ hu.1.le hq.ne'⟩
    obtain ⟨ξ, hξ, he⟩ := intermediate_value_Icc hu.1.le
      (continuous_pow q).continuousOn target
    refine ⟨ξ, lt_of_le_of_ne hξ.1 ?_, he⟩
    rintro rfl
    exact hu.1.ne ((one_pow q).symm.trans he)

end R61Finite
