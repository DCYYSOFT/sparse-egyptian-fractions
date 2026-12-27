import Explicit.ControlCost
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p B : ℕ} (D : Design k H p)
variable {q : ℕ} (e : Order k H 2) (f : D.Assign B q)
theorem control_simultaneous :
    ∃ v, ∀ n, hits (D.pulled (controlMap e) n) (D.controlPool B q) f ↔
      n ≡ v [MOD jointMod (underlying (D.controlPool B q)) f] := by
  have loc : ∀ x : D.controlPool B q, ∃ y, ∀ n, x ∈ active f →
      (occurs (D.pulled (controlMap e) n) (underlying _ x) (f x) ↔ n ≡ y [MOD underlying _ x]) := by
    intro x
    cases eq : f x with
    | none =>
      exact ⟨0,fun _ m => ((mem_filter.mp m).2 eq).elim⟩
    | some j =>
      obtain ⟨i,u⟩ := j
      have z := underlying_prime _ x
      obtain ⟨y,r⟩ := D.admissible_root z
        (fun m => D.control_allowed x (dvd_mul_of_dvd_right m p)) (controlMap e i)
      refine ⟨y,fun n _ => ?_⟩
      rw [← r n,← strip_prime (D.positive n (controlMap e i)).ne' z (D.control_allowed x)]
      exact ⟨fun h => h i u rfl,by rintro h a b g;cases g;exact h⟩
  choose r t using loc
  obtain ⟨v,w⟩ := crt_class (active f) (underlying _) r (underlying_prime _) (underlying_inj _)
  refine ⟨v,fun n => ?_⟩
  rw [jointMod,← w]
  refine ⟨fun h x m => (t x n m).mp (h x),fun h x => ?_⟩
  by_cases m : f x = none
  · rw [m];intro i j g;cases g
  · have b : x ∈ active f := mem_filter.mpr ⟨mem_univ _,m⟩
    exact (t x n b).mpr (h x b)


theorem mark_root (a : Label k) (v : q = 1 ∨ q.Prime) (u : q.Coprime D.forbidden) :
    ∃ x, ∀ n, q ∣ D.F n a ↔ n ≡ x [MOD q] := by
  rcases v with rfl|r
  · exact ⟨0,fun _ => iff_of_true (one_dvd _) (Nat.modEq_one)⟩
  exact D.admissible_root r (fun t => r.coprime_iff_not_dvd.mp u
    (dvd_mul_of_dvd_right t p)) a

theorem control_class (v : q = 1 ∨ q.Prime) (u : q.Coprime D.forbidden) :
    ∃ x, ∀ n, (n ≡ D.c [MOD D.modulus] ∧
      hits (D.pulled (controlMap e) n) (D.controlPool B q) f ∧ q ∣ D.F n (e (.inr 1))) ↔
      n ≡ x [MOD D.modulus * (D.controlJoint f*q)] := by
  obtain ⟨t,y⟩ := D.control_simultaneous e f
  obtain ⟨r,z⟩ := D.mark_root (e (.inr 1)) v u
  have a := D.control_coprime f v
  have b : D.modulus.Coprime (D.controlJoint f*q) :=
    (Nat.Coprime.of_dvd_right (dvd_mul_left _ _) ((D.control_free f).mul_left u)).symm
  have eq {m n : ℕ} (c : m.Coprime n) (i j k : ℕ) :
      (k ≡ i [MOD m] ∧ k ≡ j [MOD n]) ↔ k ≡ (Nat.chineseRemainder c i j).val [MOD m*n] :=
    ⟨fun h => Nat.chineseRemainder_modEq_unique c h.1 h.2,
    fun w => ⟨(w.of_dvd (dvd_mul_right _ _)).trans (Nat.chineseRemainder c i j).property.1,
      (w.of_dvd (dvd_mul_left _ _)).trans (Nat.chineseRemainder c i j).property.2⟩⟩
  refine ⟨Nat.chineseRemainder b D.c (Nat.chineseRemainder a t r),fun n => ?_⟩
  rw [y,z,← eq b,← eq a]
  rfl
end
end Explicit.Design
