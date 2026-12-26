import LargeGaps.FourError
import LargeGaps.Paired
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def expand_four (P : ℕ) (M : Finset ℕ) (u v s t : ℕ → ℂ) (f : ℕ → ℕ → ℂ) :=
  doubleWeight (Icc 1 P) u v (fun a d =>
    doubleWeight (Icc 1 P) s t (fun x y =>
      if x.lcm y ∈ M then f (x.lcm y) (a.lcm d) else 0))

theorem expand_four_add (P : ℕ) (M : Finset ℕ) (u v s t : ℕ → ℂ) (f g : ℕ → ℕ → ℂ) :
    expand_four P M u v s t (fun i j => f i j + g i j) =
    expand_four P M u v s t f + expand_four P M u v s t g := by
  have e (m d) : (if m ∈ M then f m d+g m d else 0) =
      (if m ∈ M then f m d else 0)+(if m ∈ M then g m d else 0) := by split <;> simp
  simp only [expand_four,doubleWeight,e,mul_add,sum_add_distrib]

theorem expand_error {P : ℕ} {M : Finset ℕ} (u v s t : ℕ → ℂ) (f g : ℕ → ℕ → ℂ)
    {B : ℝ} (bp : 0 ≤ B)
    (un : ∀ a ∈ Icc 1 P, ‖u a‖ ≤ 1) (vn : ∀ a ∈ Icc 1 P, ‖v a‖ ≤ 1)
    (sn : ∀ a ∈ Icc 1 P, ‖s a‖ ≤ 1) (tn : ∀ a ∈ Icc 1 P, ‖t a‖ ≤ 1)
    (err : ∀ m ∈ M, ∀ d ∈ Icc 1 (P^2), ‖f m d - g m d‖ ≤ B) :
    ‖expand_four P M u v s t f - expand_four P M u v s t g‖ ≤ (P:ℝ)^4*B := by
  have card : (Icc 1 P).card = P := by rw [Nat.card_Icc]; omega
  have eq : (P:ℝ)^4*B =
      ((Icc 1 P).card:ℝ)^2*(((Icc 1 P).card:ℝ)^2*B) := by rw [card]; ring
  rw [eq]
  unfold expand_four
  apply double_error _ _ _ _ _ _ un vn
  intro a ha d hd
  apply double_error _ _ _ _ _ _ sn tn
  intro x _ y _
  split
  · rename_i h
    obtain ⟨ap,au⟩ := mem_Icc.mp ha
    obtain ⟨dp,du⟩ := mem_Icc.mp hd
    apply err _ h
    rw [sq]
    exact mem_Icc.mpr ⟨Nat.lcm_pos ap dp,(Nat.lcm_le_mul ap dp).trans (Nat.mul_le_mul au du)⟩
  · simpa using bp
end
end LargeGaps
