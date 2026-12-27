import Explicit.ControlClass
namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p B q : ℕ} {ι : Type*} (D : Design k H p)
variable (E : ι → Label k) (f : D.controlPool B q → Pick ι)
theorem long_simultaneous :
    ∃ v, ∀ n, hits (D.pulled E n) (D.controlPool B q) f ↔
      n ≡ v [MOD jointMod (underlying (D.controlPool B q)) f] := by
  have loc : ∀ x : D.controlPool B q, ∃ y, ∀ n, x ∈ active f →
      (occurs (D.pulled E n) (underlying _ x) (f x) ↔ n ≡ y [MOD underlying _ x]) := by
    intro x
    cases eq : f x with
    | none =>
      exact ⟨0,fun _ m => ((mem_filter.mp m).2 eq).elim⟩
    | some j =>
      obtain ⟨i,u⟩ := j
      have z := underlying_prime _ x
      obtain ⟨y,r⟩ := D.admissible_root z
        (fun m => D.control_allowed x (dvd_mul_of_dvd_right m p)) (E i)
      refine ⟨y,fun n _ => ?_⟩
      rw [← r n,← strip_prime (D.positive n (E i)).ne' z (D.control_allowed x)]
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


theorem long_coprime (u : q = 1 ∨ q.Prime) : (jointMod (underlying (D.controlPool B q)) f).Coprime q := by
  rcases u with rfl|a
  · simp
  unfold jointMod
  refine Nat.coprime_prod_left_iff.mpr fun x _ =>
    (underlying_prime _ x).coprime_iff_not_dvd.mpr fun t => ?_
  exact (mem_filter.mp x.property).2 ((Nat.prime_dvd_prime_iff_eq (underlying_prime _ x) a).mp t)

theorem long_free : (jointMod (underlying (D.controlPool B q)) f).Coprime D.forbidden := by
  unfold jointMod
  exact Nat.coprime_prod_left_iff.mpr fun x _ =>
    (underlying_prime _ x).coprime_iff_not_dvd.mpr (D.control_allowed x)

theorem long_class (a : Label k) (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus) :
    ∃ x, ∀ n, (n ≡ D.c [MOD D.modulus] ∧
      hits (D.pulled E n) (D.controlPool B q) f ∧ q ∣ D.F n a) ↔
      n ≡ x [MOD D.modulus * (jointMod (underlying (D.controlPool B q)) f*q)] := by
  obtain ⟨t,y⟩ := D.long_simultaneous E f
  have root : ∃ x, ∀ n, q ∣ D.F n a ↔ n ≡ x [MOD q] := by
    rcases v with rfl|r
    · exact ⟨0,fun _ => iff_of_true (one_dvd _) Nat.modEq_one⟩
    exact D.admissible_root r (r.coprime_iff_not_dvd.mp u) a
  obtain ⟨r,z⟩ := root
  have a := D.long_coprime f v
  have b : D.modulus.Coprime (jointMod (underlying (D.controlPool B q)) f*q) :=
    ((Nat.Coprime.of_dvd_right (dvd_mul_left D.modulus p) (D.long_free f)).mul_left u).symm
  have eq {m n : ℕ} (c : m.Coprime n) (i j k : ℕ) :
      (k ≡ i [MOD m] ∧ k ≡ j [MOD n]) ↔ k ≡ (Nat.chineseRemainder c i j).val [MOD m*n] :=
    ⟨fun h => Nat.chineseRemainder_modEq_unique c h.1 h.2,
    fun w => ⟨(w.of_dvd (dvd_mul_right _ _)).trans (Nat.chineseRemainder c i j).property.1,
      (w.of_dvd (dvd_mul_left _ _)).trans (Nat.chineseRemainder c i j).property.2⟩⟩
  refine ⟨Nat.chineseRemainder b D.c (Nat.chineseRemainder a t r),fun n => ?_⟩
  rw [y,z,← eq b,← eq a]
end
end Explicit.Design
