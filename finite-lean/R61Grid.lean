/- DCYYSOFT · 2026 -/
import R61Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
universe v
namespace R61Finite
open scoped BigOperators

-- H. The choice domain contains exactly the required indices.
theorem stripFrom (arith : StripArithmeticGoal) : StripGoal.{v} := by
  intro ι _ s a M L q hM hML hq hs ha hc
  let T := ∑ i ∈ s, a i
  let d := 3 * M * q
  let b := L * T
  let k := (b + d - 1) / d
  have hL : 0 < L := hM.trans_le hML
  have hT : 3 * q ≤ T := by
    calc
      _ ≤ s.card * q := Nat.mul_le_mul_right q hs
      _ = ∑ _i ∈ s, q := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => (ha i hi).1)
  have pick (i : Fin (L / M)) :
      ∃ S : Finset ι, S ⊆ s ∧ 3 * (∑ j ∈ S, a j) ≤ T + 3 * q ∧
        L * (∑ j ∈ S, a j) = (k + i.val) * M * q := by
    have h : b ≤ (k + i.val) * d ∧ (k + i.val) * d < b + 3 * L * q ∧
        b + 3 * L * q ≤ 2 * b := arith M L q T i.val hM hML hq hT i.isLt
    have hr : 3 * (k + i.val) * M * q = (k + i.val) * d := by unfold d; ring
    obtain ⟨S, hS, he⟩ := hc (k + i.val)
      (by rw [hr]; exact h.1) (by rw [hr, Nat.mul_assoc 2 L]; exact h.2.1.le.trans h.2.2)
    refine ⟨S, hS, ?_, he⟩
    apply Nat.le_of_mul_le_mul_left _ hL
    calc
      L * (3 * (∑ j ∈ S, a j)) = 3 * (L * (∑ j ∈ S, a j)) := by ring
      _ = (k + i.val) * d := by rw [he]; unfold d; ring
      _ ≤ b + 3 * L * q := h.2.1.le
      _ = L * (T + 3 * q) := by unfold b; ring
  let f (i : Fin (L / M)) := Classical.choose (pick i)
  have spec (i : Fin (L / M)) : f i ⊆ s ∧ 3 * (∑ j ∈ f i, a j) ≤ T + 3 * q ∧
      L * (∑ j ∈ f i, a j) = (k + i.val) * M * q :=
    Classical.choose_spec (pick i)
  have hf : Function.Injective f := by
    intro i j he
    have eq : (k + i.val) * M * q = (k + j.val) * M * q := by
      rw [← (spec i).2.2, ← (spec j).2.2, he]
    exact Fin.ext (Nat.add_left_cancel (Nat.mul_right_cancel hM (Nat.mul_right_cancel hq eq)))
  refine ⟨Finset.univ.image f, ?_, hq, ha, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  · intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨(spec i).1, (spec i).2.1⟩

-- J. Specialize only the label universe. The actual denominators need not divide L.
theorem gridFrom (bridge : BridgeGoal) (strip : StripGoal.{0})
    (refined : RefinedGoal.{0}) : GridGoal := by
  intro H M L u hM hML hs hd hc hu
  let q := ∏ n ∈ H, n
  let a := fun n : ℕ => M * (q / n)
  have hq : 0 < q := Finset.prod_pos (fun n hn => (hd n hn).1)
  have hdvd (n : ℕ) (hn : n ∈ H) : n ∣ q :=
    Finset.dvd_prod_of_mem (fun t : ℕ => t) hn
  obtain ⟨ha, hclear⟩ := bridge H M L q hM hML hd hq hdvd hc
  obtain ⟨F, hcard, hF⟩ := strip H a M L q hM hML hq hs ha hclear
  have hnorm (n : ℕ) (hn : n ∈ H) : (a n : ℝ) / (q : ℝ) = (M : ℝ) / (n : ℝ) := by
    have hn0 := (hd n hn).1
    dsimp only [a]
    rw [Nat.cast_mul, Nat.cast_div_charZero (hdvd n hn)]
    field_simp
  have hgap : (∑ n ∈ H, gap q (a n)) =
      ∑ n ∈ H, ((M : ℝ) / (n : ℝ) - 1) * (2 - (M : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    unfold gap
    rw [hnorm n hn]
  have hr := refined H a q F u hF hu (by omega)
  let m := base u - penalty u * (∑ n ∈ H, gap q (a n)) / (H.card : ℝ)
  change 0 < m ∧ m ≤ base u ∧ (F.card : ℝ) ≤ u ^ 3 * m ^ H.card at hr
  unfold m at hr
  rw [hgap, hcard] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.1 H.card)
      (pow_nonneg (zero_le_one.trans hu.1.le) _)⟩

end R61Finite
