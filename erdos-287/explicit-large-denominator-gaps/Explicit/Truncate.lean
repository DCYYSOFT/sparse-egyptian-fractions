import Explicit.Potential
namespace Explicit.Sieve
open Finset
noncomputable section

def partialProduct (T : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) :=
  ∑ S ∈ T.powerset, if S.card < r then ∏ i ∈ S, -w i else 0

theorem insert_partial {T : Finset ℕ} {a : ℕ} (ha : a ∉ T) (w : ℕ → ℝ) (r : ℕ) :
    partialProduct (insert a T) w (r+1) =
      partialProduct T w (r+1) - w a * partialProduct T w r := by
  unfold partialProduct
  rw [sum_powerset_insert ha,sub_eq_add_neg,← neg_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro S m
  have b : a ∉ S := fun h => ha (mem_powerset.mp m h)
  simp only [card_insert_of_notMem b, Nat.succ_lt_succ_iff,prod_insert b,mul_ite,mul_zero]

def remainder (T : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) :=
  (-1:ℝ)^r * ((∏ i ∈ T, (1-w i)) - partialProduct T w r)

theorem insert_remainder {T : Finset ℕ} {a : ℕ} (ha : a ∉ T) (w : ℕ → ℝ) (r : ℕ) :
    remainder (insert a T) w (r+1) = remainder T w (r+1) + w a * remainder T w r := by
  unfold remainder
  rw [prod_insert ha,insert_partial ha,pow_succ]
  ring

theorem remainder_bounds {T : Finset ℕ} {w : ℕ → ℝ} (h : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1)
    (r : ℕ) : 0 ≤ remainder T w r ∧
    5^r * remainder T w r ≤ ∏ i ∈ T, (1 + 5*w i) := by
  induction T using Finset.induction_on generalizing r with
  | empty => cases r <;> simp [remainder,partialProduct]
  | @insert a T ha ih =>
    obtain ⟨p,q⟩ := h a (mem_insert_self _ _)
    have g : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1 := fun i m => h i (mem_insert_of_mem m)
    cases r with
    | zero =>
      simp only [remainder,partialProduct,not_lt_zero,ite_false,sum_const_zero,sub_zero,pow_zero,one_mul]
      exact ⟨prod_nonneg fun i m => sub_nonneg.mpr (h i m).2,
        prod_le_prod₀ (fun i m => sub_nonneg.mpr (h i m).2) fun i m => by linarith [(h i m).1]⟩
    | succ r =>
      rw [insert_remainder ha,prod_insert ha]
      obtain ⟨b,c⟩ := ih g r
      obtain ⟨d,e⟩ := ih g (r+1)
      refine ⟨add_nonneg d (mul_nonneg p b),?_⟩
      rw [pow_succ] at e ⊢
      linarith only [e,mul_le_mul_of_nonneg_left c p]
end
end Explicit.Sieve
