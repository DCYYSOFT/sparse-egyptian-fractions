/- DCYYSOFT · 2026 -/
import R61Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
universe v
namespace R61Finite
open scoped BigOperators

-- A. Factor out ξ^a and expand the remaining factors over the powerset.
theorem expansion : ExpansionGoal.{v} := by
  intro ι _ s a ξ hξ
  let f : ι → ℝ := fun i => 1 / ξ ^ (3 * a i)
  calc
    _ = ∏ i ∈ s, ξ ^ (a i) * (1 + f i) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      dsimp only [f]
      rw [Nat.mul_comm 3 (a i), pow_mul]
      have hx : 0 < ξ ^ (a i) := pow_pos hξ _
      field_simp
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro S _
      dsimp only [f]
      rw [Finset.prod_div_distrib, Finset.prod_const_one,
        Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_one_div]

-- B. Clear only the denominators that are known to be positive.
theorem endpoint : EndpointGoal := by
  intro u x hu hlo hhi
  have hu0 : 0 < u := lt_trans zero_lt_one hu.1
  have hx0 : 0 < x := hu0.trans_le hlo
  have hid : x ^ 2 * (base u - x - 1 / x ^ 2) =
      (x - u) * (u ^ 2 - x) * (x + 1 / u ^ 3) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hu0.ne')
    calc
      _ = u ^ 3 * ((x - u) * (u ^ 2 - x) * (x + 1 / u ^ 3)) +
          x * (x - u) * (1 + u - u ^ 5) := by
        unfold base
        field_simp; ring
      _ = _ := by rw [hu.2]; ring
  refine ⟨hid, ?_⟩
  have hp : 0 ≤ (x - u) * (u ^ 2 - x) * (x + 1 / u ^ 3) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)) (by positivity)
  rw [← hid] at hp
  have h := (mul_le_mul_iff_right₀ (pow_pos hx0 2)).mp
    (show x ^ 2 * 0 ≤ x ^ 2 * (base u - x - 1 / x ^ 2) by simpa using hp)
  linarith

-- C. Preserve the full family of labels. Never quotient by equal numerical weights.
theorem basicFrom (expand : ExpansionGoal.{v}) (point : EndpointGoal) :
    BasicGoal.{v} := by
  intro ι _ s a q F u ξ hF hu hξ hq
  have hξ0 : 0 < ξ := lt_trans zero_lt_one hξ
  have hu0 : 0 < u := lt_trans zero_lt_one hu.1
  let term : Finset ι → ℝ :=
    fun S => ξ ^ (∑ i ∈ s, a i) / ξ ^ (3 * (∑ i ∈ S, a i))
  constructor
  · rw [expand s a ξ hξ0]
    have hsub : F ⊆ s.powerset :=
      fun S hS => Finset.mem_powerset.mpr (hF.2.2 S hS).1
    calc
      (F.card : ℝ) = ∑ _S ∈ F, (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ F, u ^ 3 * term S := by
        refine Finset.sum_le_sum ?_
        intro S hS
        have hp := pow_le_pow_right₀ hξ.le (hF.2.2 S hS).2
        rw [pow_add, Nat.mul_comm 3 q, pow_mul ξ q 3, hq, mul_comm _ (u ^ 3)] at hp
        dsimp only [term]
        rw [← mul_div_assoc]
        exact (one_le_div₀ (pow_pos hξ0 _)).mpr hp
      _ ≤ ∑ S ∈ s.powerset, u ^ 3 * term S :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (by intro S _ _; dsimp only [term]; positivity)
      _ = _ := by rw [Finset.mul_sum]
  · apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu0.le _)
    calc
      _ ≤ ∏ _i ∈ s, base u := by
        refine Finset.prod_le_prod₀ (by intro i _; positivity) ?_
        intro i hi
        have lo := pow_le_pow_right₀ hξ.le (hF.2.1 i hi).1
        have hi' := pow_le_pow_right₀ hξ.le (hF.2.1 i hi).2
        rw [hq] at lo
        rw [Nat.mul_comm 2 q, pow_mul, hq] at hi'
        exact (point u _ hu lo hi').2
      _ = _ := by rw [Finset.prod_const]

theorem basic : BasicGoal.{v} := basicFrom expansion endpoint

-- G. omega is confined to linear statements after products have been isolated.
theorem ceilDivBounds (b d : ℕ) (hd : 0 < d) :
    b ≤ (b + d - 1) / d * d ∧ (b + d - 1) / d * d < b + d := by
  have hr := Nat.mod_lt (b + d - 1) hd
  have he := Nat.mod_add_div (b + d - 1) d
  rw [Nat.mul_comm d _] at he
  omega

theorem stripArithmetic : StripArithmeticGoal := by
  intro M L q T i hM _ hq hT hi
  let d := 3 * M * q
  let b := L * T
  let k := (b + d - 1) / d
  change b ≤ (k + i) * d ∧ (k + i) * d < b + 3 * L * q ∧ b + 3 * L * q ≤ 2 * b
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨hlo,hhi⟩ := ceilDivBounds b d hd
  have hc : (i + 1) * d ≤ 3 * L * q := by
    calc
      _ ≤ (L / M) * d := Nat.mul_le_mul_right d hi
      _ = 3 * (L / M * M) * q := by unfold d; ring
      _ ≤ _ := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 3 (Nat.div_mul_le_self L M))
  have hlast : 3 * L * q ≤ b := by
    calc
      _ = L * (3 * q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left L hT
  rw [Nat.add_mul]
  rw [Nat.add_mul, Nat.one_mul] at hc
  change b ≤ k * d at hlo
  change k * d < b + d at hhi
  omega

-- Closing the existential requires a root as well as the unrestricted grid theorem.
theorem closeGrid (roots : RootsExist) (all : GridGoal) : ClosedGridGoal := by
  obtain ⟨u, hu, _⟩ := roots.1
  exact ⟨u, hu, fun H M L => all H M L u⟩

end R61Finite
