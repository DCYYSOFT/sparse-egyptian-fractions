import Explicit.SecondCost
namespace Explicit.Distribution
open LargeGaps Real Finset SieveBound
noncomputable section
variable {H M R p : ℕ} {l u : ℝ} {I : Finset PrimitiveChar}

theorem prime_second (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (p : 0 < R) (r : R^2 ≤ scale M) (v : ∀ x ∈ I, x.q ≤ R) :
    ∑ x ∈ I, ‖primeInterval x l u‖^2 ≤ (scale M:ℝ)^2 * exp (Z (scale M)/10) := by
  simp only [prime_block _ s.ord]
  refine second h m s p r v _ fun n t => (logWeight_le h m s t).trans ?_
  have a := log_absorb h m (R := scale M) le_rfl (j := 1)
    (by rw [Nat.cast_one];exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ H by omega)))
  rw [pow_one] at a
  linarith

theorem prime_merge (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (d : Clear (scale M) p) (rp : 0 < R) (r : R^2 ≤ scale M)
    (v : ∀ x ∈ I, p.Coprime x.q ∧ x.χ ≠ 1 ∧ x.q ≤ R)
    (a : ∑ x ∈ I with ¬(x.q:ℝ) ≤ exp (Z (scale M)), ‖primeInterval x l u‖ / x.q ≤
      scale M * exp (-Z (scale M)/2)) :
    ∑ x ∈ I, conductorWeight H x.q * ‖primeInterval x l u‖ ≤
      scale M * exp (-Z (scale M)/10) := by
  have b : ∀ x ∈ I, x.q ≤ R := fun x t => (v x t).2.2
  refine merge h m ((Nat.le_self_pow (by decide) _).trans r) b _ (fun _ _ => norm_nonneg _)
    a (prime_second h m s rp r b) (prime_head h m d s _ ?_)
  intro x t
  obtain ⟨i,j⟩ := mem_filter.mp t
  exact ⟨(v x i).1,(v x i).2.1,j⟩
end
end Explicit.Distribution
