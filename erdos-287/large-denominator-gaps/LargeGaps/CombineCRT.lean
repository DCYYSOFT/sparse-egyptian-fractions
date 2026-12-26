import LargeGaps.PrimeRoots
namespace LargeGaps
open Finset
variable {α : Type*}

theorem combine_crt (A : Finset α) (v : α → ℕ)
    (hv : Function.Injective v) (hp : ∀ p, (v p).Prime)
    (C : α → ℕ → Prop) (h : ∀ p ∈ A, ∃ x, ∀ n, C p n ↔ n ≡ x [MOD v p]) :
    ∃ x, ∀ n, (∀ p ∈ A, C p n) ↔ n ≡ x [MOD ∏ p ∈ A, v p] := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp [Nat.modEq_one]⟩
  | @insert a A ha ih =>
    obtain ⟨x,e⟩ := h a (mem_insert_self _ _)
    obtain ⟨y,d⟩ := ih (fun p m => h p (mem_insert_of_mem m))
    have u : (v a).Coprime (∏ p ∈ A, v p) := Nat.coprime_prod_right_iff.mpr
      (fun p m => (Nat.coprime_primes (hp a) (hp p)).mpr (fun t => ha (hv t ▸ m)))
    let q := Nat.chineseRemainder u x y
    refine ⟨q.val,?_⟩
    intro n
    rw [prod_insert ha,forall_mem_insert,e,d,← Nat.modEq_and_modEq_iff_modEq_mul u]
    exact and_congr ⟨fun k => k.trans q.property.1.symm,fun k => k.trans q.property.1⟩
      ⟨fun k => k.trans q.property.2.symm,fun k => k.trans q.property.2⟩

theorem away_modulus {w : ℕ} (p : Above w) : (modulus w).Coprime p.val := by
  apply Nat.coprime_prod_left_iff.mpr
  intro q h
  apply (Nat.coprime_primes q.property p.property.1).mpr
  exact ((Nat.le_of_lt_succ (mem_range.mp (mem_subtype.mp h))).trans_lt p.property.2).ne

theorem joint_coprime {w : ℕ} {ι : Type*} (S : Finset (Above w)) (f : S → Pick ι) :
    (modulus w).Coprime (jointMod (underlying S) f) :=
  Nat.coprime_prod_right_iff.mpr fun p _ => away_modulus p.val
end LargeGaps
