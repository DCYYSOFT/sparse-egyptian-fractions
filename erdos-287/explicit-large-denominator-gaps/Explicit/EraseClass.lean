import Explicit.ForcedIsolation
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p B : ℕ} (D : Design k H p)
variable {ι : Type*} (e : ι → Label k)
variable (r : Above (H^2))
theorem erase_allowed (x : (D.poolAt B).erase r) :
    ¬ underlying _ x ∣ D.forbidden :=
  D.allowed ⟨x.val,(mem_erase.mp x.property).2⟩
theorem erase_neq (x : (D.poolAt B).erase r) :
    ¬ underlying _ x ∣ r.val := fun t =>
  (mem_erase.mp x.property).1 (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq (underlying_prime _ x) r.property.1).mp t))

variable (f : (D.poolAt B).erase r → Pick ι)

theorem erase_simultaneous :
    ∃ v, ∀ n, hits (D.pulled e n) ((D.poolAt B).erase r) f ↔
      n ≡ v [MOD jointMod (underlying ((D.poolAt B).erase r)) f] := by
  have loc : ∀ q : (D.poolAt B).erase r, ∃ x, ∀ n, q ∈ active f →
      (occurs (D.pulled e n) (underlying _ q) (f q) ↔ n ≡ x [MOD underlying _ q]) := by
    intro q
    cases eq : f q with
    | none =>
      exact ⟨0,fun _ m => ((mem_filter.mp m).2 eq).elim⟩
    | some j =>
      obtain ⟨i,u⟩ := j
      have z := underlying_prime _ q
      obtain ⟨x,root⟩ := D.admissible_root z
        (fun m => D.erase_allowed r q (dvd_mul_of_dvd_right m p)) (e i)
      refine ⟨x,fun n _ => ?_⟩
      rw [← root n,← strip_prime (D.positive n (e i)).ne' z (D.erase_allowed r q)]
      exact ⟨fun h => h i u rfl,by rintro h a b g;cases g;exact h⟩
  choose r t using loc
  obtain ⟨v,w⟩ := crt_class (active f) (underlying _) r (underlying_prime _) (underlying_inj _)
  refine ⟨v,fun n => ?_⟩
  rw [jointMod,← w]
  refine ⟨fun h q m => (t q n m).mp (h q),fun h q => ?_⟩
  by_cases m : f q = none
  · rw [m];intro i j g;cases g
  · have b : q ∈ active f := mem_filter.mpr ⟨mem_univ _,m⟩
    exact (t q n b).mpr (h q b)

end
end Explicit.Design
