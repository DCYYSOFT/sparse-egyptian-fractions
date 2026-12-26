import LargeGaps.CombineCRT
namespace LargeGaps.Lines.Screen
open Finset
variable {ι : Type*} {L : Lines ι} {w c : ℕ} (s : L.Screen w c)
include s

theorem hits_class {S : Finset (Above w)} (f : S → Pick ι) :
    ∃ x, ∀ n, hits (L.eval n) S f ↔ n ≡ x [MOD jointMod (underlying S) f] := by
  classical
  let C := fun (p : S) n => occurs (L.eval n) (underlying S p) (f p)
  have h (p : S) (m : p ∈ active f) :
      ∃ x, ∀ n, C p n ↔ n ≡ x [MOD underlying S p] := by
    obtain ⟨⟨i,k⟩,e⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp m).2
    obtain ⟨x,u⟩ := s.root_at p.val i
    refine ⟨x,fun n => ?_⟩
    rw [← show p.val.val ∣ L.eval n i ↔ n ≡ x [MOD underlying S p] from u n]
    exact ⟨fun a => a i k e,fun a j l t => by rw [e] at t; cases t; exact a⟩
  obtain ⟨x,hx⟩ := combine_crt (active f) (underlying S) (underlying_inj S) (underlying_prime S) C h
  refine ⟨x,fun n => ?_⟩
  rw [jointMod,← hx]
  refine ⟨fun v p _ => v p,fun v p => ?_⟩
  by_cases e : f p = none
  · simp [e,occurs]
  exact v p (mem_filter.mpr ⟨mem_univ _,e⟩)

theorem full_class {S : Finset (Above w)} (f : S → Pick ι) :
    ∃ x, ∀ n, (n ≡ c [MOD modulus w] ∧ hits (L.eval n) S f) ↔
      n ≡ x [MOD modulus w * jointMod (underlying S) f] := by
  obtain ⟨y,h⟩ := s.hits_class f
  have u := joint_coprime S f
  let x := Nat.chineseRemainder u c y
  refine ⟨x.val,?_⟩
  intro n
  rw [h,← Nat.modEq_and_modEq_iff_modEq_mul u]
  exact and_congr ⟨fun k => k.trans x.property.1.symm,fun k => k.trans x.property.1⟩
    ⟨fun k => k.trans x.property.2.symm,fun k => k.trans x.property.2⟩
end LargeGaps.Lines.Screen
