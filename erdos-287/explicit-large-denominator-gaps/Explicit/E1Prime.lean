import Explicit.LongTotal
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound
noncomputable section
variable {H M p : ℕ} {l u : ℝ} {I : Finset PrimitiveChar}

theorem e1_prime (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (d : Clear (scale M) p)
    (v : ∀ x ∈ I, p.Coprime x.q ∧ x.χ ≠ 1 ∧ x.q ≤ maxLevel (scale M)) :
    ∑ x ∈ I, conductorWeight H x.q * ‖primeInterval x l u‖ ≤
      scale M * exp (-Z (scale M)/10) := by
  refine prime_merge h m s d (level_range h m).1 (level_le h m le_rfl) v ?_
  refine long_reduction h m s _ (fun x t => (v x (mem_filter.mp t).1).2.2)
    (fun x t => (v x (mem_filter.mp t).1).2.1) ?_
  exact long_total h m s (mu_support h m) (lambda_support h m) fun x t =>
    ⟨(lt_of_not_ge (mem_filter.mp t).2).le,(v x (mem_filter.mp t).1).2.2⟩
end
end Explicit.Distribution
