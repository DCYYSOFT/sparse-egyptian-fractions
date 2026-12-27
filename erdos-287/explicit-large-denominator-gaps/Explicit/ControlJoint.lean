import Explicit.ControlLevel
namespace Explicit.Design
open Geometry LargeGaps Real Filter Mark Finset Distribution
noncomputable section
variable {k H p M q B : ℕ} (D : Design k H p) (w : ShortChoice)
variable (f : D.Assign B q)

theorem control_allowed (x : D.controlPool B q) :
    ¬underlying _ x ∣ D.forbidden := D.allowed ⟨x.val,(mem_filter.mp x.property).1⟩

theorem control_coprime (u : q = 1 ∨ q.Prime) : (D.controlJoint f).Coprime q := by
  rcases u with rfl|a
  · simp
  unfold controlJoint jointMod
  refine Nat.coprime_prod_left_iff.mpr fun x _ =>
    (underlying_prime _ x).coprime_iff_not_dvd.mpr fun t => ?_
  exact (mem_filter.mp x.property).2 ((Nat.prime_dvd_prime_iff_eq (underlying_prime _ x) a).mp t)

theorem control_squarefree : Squarefree (D.controlJoint f) := by
  have h := Nat.squarefree_prod_primeFactors (D.controlJoint f)
  rw [controlJoint,joint_factors (underlying_prime _) (underlying_inj _),
    prod_image (underlying_inj _).injOn] at h
  exact h

theorem control_free : (D.controlJoint f).Coprime D.forbidden := by
  unfold controlJoint jointMod
  exact Nat.coprime_prod_left_iff.mpr fun x _ =>
    (underlying_prime _ x).coprime_iff_not_dvd.mpr (D.control_allowed x)

theorem mark_valid (m : onset H ≤ M) (c : Clear (scale M) p)
    (a : Label k) (u : q ∈ w.markSet (scale M)) :
    (q = 1 ∨ q.Prime) ∧ q.Coprime D.forbidden := by
  by_cases z : q = 1
  · simp [z]
  obtain ⟨t,h,_⟩ := w.mark_scale D m c a u z
  exact ⟨Or.inr t,t.coprime_iff_not_dvd.mpr h⟩
end
end Explicit.Design
