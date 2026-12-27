import Explicit.ForcedSheet
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps
noncomputable section
variable {k H p B : ℕ} (D : Design k H p) (e : Order k H 2)
variable (i : Fin 2) (q : Above (H^2))

theorem forced_isolated {n : ℕ} (v : ∀ a, D.F n a ≤ B)
    (d : q.val ∣ D.F n (e (.inr i))) (a : ¬q.val ∣ D.modulus) :
    isolated (D.forcedPull e i q.val n) ((D.poolAt B).erase q) := by
  obtain ⟨f,g,h⟩ := D.pulled_isolated e e.injective v
  have b (j) : D.forcedPull e i q.val n j ∣ D.pulled e n j := by
    unfold forcedPull
    split
    · exact strip_dvd _ _
    · exact dvd_refl _
  refine ⟨fun j => ?_,?_,?_⟩
  · unfold forcedPull
    split
    · exact strip_positive _ _
    · exact f j
  · intro j r t
    obtain ⟨x,c⟩ := g j r (Nat.primeFactors_mono (b j) (f j).ne' t)
    have z : x.val ≠ q := by
      intro w
      have m : q.val = r := by rw [← w];exact c
      have y : q.val ∣ D.forcedPull e i q.val n j := by rw [← m] at t; exact Nat.dvd_of_mem_primeFactors t
      have u : j = .inr i := e.injective (D.S.unique_root q.property.1 a D.comp
        ((y.trans (b j)).trans (strip_dvd _ _)) d)
      rw [forcedPull,ite_eq_left u] at y
      exact q.property.1.coprime_iff_not_dvd.mp (strip_coprime _ _).symm y
    exact ⟨⟨x.val,mem_erase.mpr ⟨z,x.property⟩⟩,c⟩
  · intro x j k t r
    exact h ⟨x.val,(mem_erase.mp x.property).2⟩ j k (t.trans (b j)) (r.trans (b k))

theorem forced_hits (n : ℕ) (f : (D.poolAt B).erase q → Pick (Fin (H-2) ⊕ Fin 2)) :
    hits (D.forcedPull e i q.val n) ((D.poolAt B).erase q) f ↔
      hits (D.pulled e n) ((D.poolAt B).erase q) f := by
  unfold hits occurs
  refine forall_congr' fun x => forall_congr' fun j => forall_congr' fun _ => imp_congr_right fun _ => ?_
  have z : ¬underlying _ x ∣ q.val := by
    intro t
    exact (mem_erase.mp x.property).1 (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq (underlying_prime _ x) q.property.1).mp t))
  unfold forcedPull
  split
  · exact strip_prime (strip_positive _ _).ne' (underlying_prime _ x) z
  · rfl
end
end Explicit.Design
