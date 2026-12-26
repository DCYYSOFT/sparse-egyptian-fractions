import LargeGaps.ShellTail
namespace LargeGaps
open Finset Filter DirichletCharacter
open scoped SchwartzMap Topology
noncomputable section

theorem finite_char_head (Q : ℕ) : Finite {x : PrimitiveChar // x.q ≤ Q ∧ x.χ ≠ 1} := by
  have : NeZero Q.factorial := ⟨(Nat.factorial_pos _).ne'⟩
  let H := {x : PrimitiveChar // x.q ≤ Q ∧ x.χ ≠ 1}
  have d (x : H) := Nat.dvd_factorial x.val.pos x.property.1
  let f : H → DirichletCharacter ℂ Q.factorial := fun x => changeLevel (d x) x.val.χ
  exact Finite.of_injective f (fun x y e => Subtype.ext (PrimitiveChar.lift_unique _ _ (d x) (d y) e))

theorem char_head (B : ℝ) (Q : ℕ) (F : ℕ → PrimitiveChar → ℝ) (Y : ℕ → ℝ)
    (p : ∀ᶠ N in atTop, 0 < Y N)
    (h : ∀ x : PrimitiveChar, x.χ ≠ 1 → Tendsto (fun N => F N x / Y N) atTop (𝓝 0))
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ N in atTop, ∀ I : Finset PrimitiveChar, (∀ x ∈ I, x.q ≤ Q ∧ x.χ ≠ 1) →
      (∑ x ∈ I, charCost B x * F N x) ≤ ε*Y N := by
  have := finite_char_head Q
  let D := (Q:ℝ)^2+1
  have dp : 0 < D := by unfold D; positivity
  have u : ∀ᶠ N in atTop, ∀ x : {x : PrimitiveChar // x.q ≤ Q ∧ x.χ ≠ 1},
      charCost B x * (F N x / Y N) < ε/D := by
    apply eventually_all.mpr
    intro x
    have t := (h x x.property.2).const_mul (charCost B x)
    rw [mul_zero] at t
    exact t.eventually (gt_mem_nhds (by positivity))
  filter_upwards [p,u] with N np v I hi
  have b (x : PrimitiveChar) (m : x ∈ I) : charCost B x*F N x ≤ ε/D*Y N := by
    rw [← div_le_iff₀ np,mul_div_assoc]
    exact (v ⟨x,hi x m⟩).le
  apply (sum_le_sum b).trans
  rw [sum_const,nsmul_eq_mul]
  have le : (I.card:ℝ) ≤ D := le_trans (by exact_mod_cast PrimitiveChar.count (fun x m => (hi x m).1) :
      (I.card:ℝ) ≤ (Q:ℝ)^2) (le_add_of_nonneg_right zero_le_one)
  apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ ε/D*Y N)).trans
  exact le_of_eq (by field_simp)
end
end LargeGaps
