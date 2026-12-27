import Explicit.PrimeMean
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p B d : ℕ} (D : Design k H p)
variable (e : Order k H d) (f : D.poolAt B → Pick (Fin (H-d)))

theorem off_simultaneous :
    ∃ v, ∀ n, hits (LargeGaps.off e (D.reduced n)) (D.poolAt B) f ↔
      n ≡ v [MOD jointMod (underlying (D.poolAt B)) f] := by
  have sol : ∀ q : D.poolAt B, ∃ x, ∀ n, q ∈ active f →
      (occurs (LargeGaps.off e (D.reduced n)) (underlying _ q) (f q) ↔ n ≡ x [MOD underlying _ q]) := by
    intro q
    cases eq : f q with
    | none =>
      exact ⟨0,fun _ m => ((mem_filter.mp m).2 eq).elim⟩
    | some j =>
      obtain ⟨i,u⟩ := j
      have z := underlying_prime _ q
      obtain ⟨x,r⟩ := D.admissible_root z
        (fun m => D.allowed q (dvd_mul_of_dvd_right m p)) (e (.inl i))
      refine ⟨x,fun n _ => ?_⟩
      rw [← r n,← strip_prime (D.positive n (e (.inl i))).ne' z (D.allowed q)]
      exact ⟨fun h => h i u rfl,by rintro h a b g;cases g;exact h⟩
  choose r t using sol
  obtain ⟨v,w⟩ := crt_class (active f) (underlying _) r (underlying_prime _) (underlying_inj _)
  refine ⟨v,fun n => ?_⟩
  rw [jointMod,← w]
  refine ⟨fun h q m => (t q n m).mp (h q),fun h q => ?_⟩
  by_cases m : f q = none
  · rw [m];intro i j g;cases g
  · have b : q ∈ active f := mem_filter.mpr ⟨mem_univ _,m⟩
    exact (t q n b).mpr (h q b)

def joint := jointMod (underlying (D.poolAt B)) f
theorem joint_coprime : D.modulus.Coprime (D.joint f) := by
  unfold joint jointMod
  exact Nat.coprime_prod_right_iff.mpr fun q _ => Nat.Coprime.symm
    ((underlying_prime _ q).coprime_iff_not_dvd.mpr
      fun m => D.allowed q (dvd_mul_of_dvd_right m p))

theorem off_class :
    ∃ v, ∀ n, (n ≡ D.c [MOD D.modulus] ∧ hits (LargeGaps.off e (D.reduced n)) (D.poolAt B) f) ↔
      n ≡ v [MOD D.modulus * D.joint f] := by
  obtain ⟨x,t⟩ := D.off_simultaneous e f
  refine ⟨Nat.chineseRemainder (D.joint_coprime f) D.c x,fun n => ?_⟩
  rw [t]
  exact ⟨fun h => Nat.chineseRemainder_modEq_unique (D.joint_coprime f) h.1 h.2,
    fun m => ⟨(m.of_dvd (dvd_mul_right _ _)).trans (Nat.chineseRemainder (D.joint_coprime f) D.c x).property.1,
      (m.of_dvd (dvd_mul_left _ _)).trans (Nat.chineseRemainder (D.joint_coprime f) D.c x).property.2⟩⟩

theorem off_isolated {n : ℕ} (h : ∀ a, D.F n a ≤ B) :
    isolated (LargeGaps.off e (D.reduced n)) (D.poolAt B) := by
  obtain ⟨u,v,w⟩ := D.isolation h
  exact ⟨fun _ => u _, fun _ => v _, fun q _ _ a b => Sum.inl.inj (e.injective (w q _ _ a b))⟩
end
end Explicit.Design
