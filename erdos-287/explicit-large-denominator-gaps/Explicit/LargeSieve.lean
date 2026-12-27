import Explicit.SieveFiber
namespace Explicit.SieveBound
open LargeGaps Finset
open scoped Classical
noncomputable section
variable {R b : ℕ}
theorem large_sieve (p : 0 < R) (I : Finset PrimitiveChar) (u : ∀ x ∈ I, x.q ≤ R)
    (S : Finset ℕ) (h : ∀ n ∈ S, n ≤ b) (z : ℕ → ℂ) :
    (∑ x ∈ I, ‖∑ n ∈ S, z n * x.val n‖^2) ≤
      (4*(R:ℝ)^2+20*b) * ∑ n ∈ S, ‖z n‖^2 := by
  refine le_trans ?_ (additive (separated p b) z S h)
  rw [← sum_fiberwise_of_maps_to (s := I) (g := PrimitiveChar.q) (t := Icc 1 R)
    (fun x t => mem_Icc.mpr ⟨x.pos,u x t⟩),
    ← sum_fiberwise_of_maps_to (s := farey R) (g := Prod.fst) (t := Icc 1 R)
      (fun i t => (mem_product.mp (mem_filter.mp t).1).1)]
  apply sum_le_sum
  intro q t
  let _ : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp t).1⟩
  exact fiber_sum I S z t
end
end Explicit.SieveBound
