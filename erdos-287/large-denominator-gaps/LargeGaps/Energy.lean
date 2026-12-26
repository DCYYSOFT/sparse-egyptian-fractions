import LargeGaps.ReciprocalCount
namespace LargeGaps
open Finset

abbrev Four := (ℕ × ℕ) × (ℕ × ℕ)
def lhs (z : Four) := (z.1.1+z.1.2)*(z.2.1*z.2.2)
def rhs (z : Four) := (z.2.1+z.2.2)*(z.1.1*z.1.2)
def energy (S : Finset ℕ) (m : ℕ) :=
  (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun z => lhs z ≡ rhs z [MOD m]).card

theorem energy_bound (M S : Finset ℕ) (T : ℕ)
    (pos : ∀ y ∈ S, 0 < y)
    (bnd : ∀ z ∈ S ×ˢ S, ((z.1*z.2)^2).divisors.card ≤ T)
    (diff : ∀ z ∈ (S ×ˢ S) ×ˢ (S ×ˢ S), lhs z ≠ rhs z →
      (lhs z-rhs z+(rhs z-lhs z)).divisors.card ≤ T) :
    (∑ m ∈ M, energy S m) ≤ (M.card*S.card^2+S.card^4)*T := by
  let U := S ×ˢ S
  have diag : ((U ×ˢ U).filter fun z => lhs z = rhs z).card ≤ U.card*T := by
    have conv (p : Four → Prop) [DecidablePred p] :
        ((U ×ˢ U).filter p).card = ∑ z ∈ U ×ˢ U, if p z then 1 else 0 := by simp
    rw [conv,sum_product]
    calc
      _ ≤ ∑ _ ∈ U, T := by
        apply sum_le_sum
        intro z hz
        obtain ⟨a,b⟩ := mem_product.mp hz
        have h := (reciprocal_fibre S pos (pos _ a) (pos _ b)).trans (bnd z hz)
        have w : ((S ×ˢ S).filter (fun x => equation z.1 z.2 x.1 x.2)).card =
            ∑ x ∈ S ×ˢ S, if equation z.1 z.2 x.1 x.2 then 1 else 0 := by simp
        rw [w] at h
        exact h
      _ = _ := by simp
  apply (count_congruences M (U ×ˢ U) lhs rhs T diff).trans
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left M.card diag) _).trans
  unfold U
  simp only [card_product]
  exact le_of_eq (by ring)
end LargeGaps
