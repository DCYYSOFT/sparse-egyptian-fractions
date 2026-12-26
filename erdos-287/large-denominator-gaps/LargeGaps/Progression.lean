import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring
namespace LargeGaps
open Finset
variable {α : Type*}

theorem local_root {a q : ℕ} (pos : q ≠ 0) (unit : a.Coprime q) :
    ∃ u : ℕ, q ∣ a*u+1 := by
  let : NeZero q := ⟨pos⟩
  let v := ZMod.unitOfCoprime a unit
  refine ⟨(-((v⁻¹ : (ZMod q)ˣ) : ZMod q)).val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    ZMod.natCast_zmod_val,mul_neg,← ZMod.coe_unitOfCoprime a unit]
  change -((v : ZMod q) * ((v⁻¹ : (ZMod q)ˣ) : ZMod q)) + 1 = 0
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one,neg_add_cancel]

theorem simultaneous_root (E : Finset α) (q a b : α → ℕ)
    (nz : ∀ e ∈ E, q e ≠ 0) (pp : Set.Pairwise E (Function.onFun Nat.Coprime q))
    (unit : ∀ e ∈ E, (a e).Coprime (q e)) (eq : ∀ e ∈ E, a e ≡ b e [MOD q e]) :
    ∃ u < ∏ e ∈ E, q e, ∀ e ∈ E, q e ∣ a e*u+1 ∧ q e ∣ b e*u+1 := by
  classical
  have h : ∀ e, ∃ x, e ∈ E → q e ∣ a e*x+1 := by
    intro e
    by_cases he : e ∈ E
    · obtain ⟨x,hx⟩ := local_root (nz e he) (unit e he)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose x hx using h
  let u := Nat.chineseRemainderOfFinset x q E nz pp
  refine ⟨u.val,Nat.chineseRemainderOfFinset_lt_prod x q nz pp,?_⟩
  intro e he
  have ha := (((u.property e he).mul_left (a e)).add_right 1).dvd_iff (dvd_refl _)
  have hb := (((eq e he).mul_right u.val).add_right 1).dvd_iff (dvd_refl _)
  exact ⟨ha.mpr (hx e he), hb.mp (ha.mpr (hx e he))⟩

theorem incident_product {n : ℕ} (E : Finset α) (q : α → ℕ)
    (pp : Set.Pairwise E (Function.onFun Nat.Coprime q)) (h : ∀ e ∈ E, q e ∣ n) :
    (∏ e ∈ E, q e) ∣ n := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [prod_insert he]
    have cf : (q e).Coprime (∏ i ∈ S, q i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact pp (mem_insert_self e S) (mem_insert_of_mem hi) (by rintro rfl; contradiction)
    exact cf.mul_dvd_of_dvd_of_dvd (h e (mem_insert_self e S))
      (ih (pp.mono (show (S : Set α) ⊆ ↑(insert e S) from fun _ hi => mem_insert_of_mem hi))
      (fun i hi => h i (mem_insert_of_mem hi)))

theorem integral_form {k P u I : ℕ} (hI : I ∣ P) (hu : I ∣ k*u+1) (n : ℕ) :
    I * (k*(P/I)*n + (k*u+1)/I) = k*(P*n+u)+1 := by
  rw [mul_add,Nat.mul_div_cancel' hu]
  calc
    _ = k*(I*(P/I))*n + (k*u+1) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hI]; ring
end LargeGaps
