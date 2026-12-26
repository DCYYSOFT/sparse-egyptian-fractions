import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace LargeGaps
open Finset

theorem moduli {a b : ℕ} (M : Finset ℕ) (h : a ≠ b) :
    (M.filter (fun m => a ≡ b [MOD m])).card ≤ (a-b+(b-a)).divisors.card := by
  apply card_le_card
  intro m hm
  have he := (mem_filter.mp hm).2
  apply Nat.mem_divisors.mpr
  refine ⟨?_,by omega⟩
  rcases le_total a b with e|e
  · rw [Nat.sub_eq_zero_of_le e,zero_add]
    exact (Nat.modEq_iff_dvd' e).mp he
  · rw [Nat.sub_eq_zero_of_le e,add_zero]
    exact (Nat.modEq_iff_dvd' e).mp he.symm

theorem count_congruences {α : Type*} (M : Finset ℕ) (S : Finset α) (a b : α → ℕ)
    (T : ℕ) (bound : ∀ i ∈ S, a i ≠ b i → (a i-b i+(b i-a i)).divisors.card ≤ T) :
    (∑ m ∈ M, (S.filter fun i => a i ≡ b i [MOD m]).card) ≤
      M.card * (S.filter fun i => a i = b i).card + S.card * T := by
  have eq (m) : (S.filter fun i => a i ≡ b i [MOD m]).card =
      ∑ i ∈ S, if a i ≡ b i [MOD m] then 1 else 0 := by simp
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ S, ((if a i = b i then M.card else 0) + T) := by
      apply sum_le_sum
      intro i hi
      by_cases h : a i = b i
      · simp [h,Nat.ModEq]
      · rw [ite_eq_right h,zero_add]
        simpa using (moduli M h).trans (bound i hi h)
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
      simp [mul_comm]

theorem product_fibre (L X : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    ((L ×ˢ X).filter fun z => z.1*z.2 = n).card ≤ n.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨⟨z.2,(mem_filter.mp hz).2.symm⟩,hn.ne'⟩
  · intro z hz w hw e
    have f := (mem_filter.mp hz).2
    have g := (mem_filter.mp hw).2
    have p : 0 < z.1 := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at f; omega
    apply Prod.ext e
    exact Nat.eq_of_mul_eq_mul_left p (f.trans (by rw [e];exact g.symm))

theorem product_average (M L X : Finset ℕ) (T : ℕ)
    (pos : ∀ z ∈ L ×ˢ X, 0 < z.1*z.2)
    (bnd : ∀ z ∈ L ×ˢ X, (z.1*z.2).divisors.card ≤ T)
    (diff : ∀ z ∈ L ×ˢ X, ∀ w ∈ L ×ˢ X, z.1*z.2 ≠ w.1*w.2 →
      (z.1*z.2-w.1*w.2+(w.1*w.2-z.1*z.2)).divisors.card ≤ T) :
    (∑ m ∈ M, (((L ×ˢ X) ×ˢ (L ×ˢ X)).filter
      fun z => z.1.1*z.1.2 ≡ z.2.1*z.2.2 [MOD m]).card) ≤
    M.card * ((L.card*X.card)*T) + (L.card*X.card)*(L.card*X.card)*T := by
  let S := L ×ˢ X
  let f (z : ℕ × ℕ) := z.1*z.2
  have diag : ((S ×ˢ S).filter fun z => f z.1 = f z.2).card ≤ S.card*T := by
    have conv (p : (ℕ × ℕ) × (ℕ × ℕ) → Prop) [DecidablePred p] :
        ((S ×ˢ S).filter p).card = ∑ z ∈ S ×ˢ S, if p z then 1 else 0 := by simp
    rw [conv, sum_product]
    calc
      _ ≤ ∑ _ ∈ S, T := by
        apply sum_le_sum
        intro z hz
        have h := (product_fibre L X _ (pos z hz)).trans (bnd z hz)
        simpa [f,S,eq_comm] using h
      _ = _ := by simp
  have h := count_congruences M (S ×ˢ S) (fun z => f z.1) (fun z => f z.2) T
    (fun z hz => diff _ (mem_product.mp hz).1 _ (mem_product.mp hz).2)
  apply h.trans
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    simpa only [S,card_product] using diag
  · simp [S]
end LargeGaps
