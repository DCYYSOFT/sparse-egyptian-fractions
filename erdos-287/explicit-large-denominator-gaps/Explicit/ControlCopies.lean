import Explicit.ControlJoint
namespace Explicit.Design
open Geometry LargeGaps Real Mark Finset
noncomputable section
variable {k H p q B n : ℕ} (D : Design k H p)
def controlCopies (H n q : ℕ) : ℝ :=
  let C := (Fintype.card (ControlIndex H):ℝ)*3+1
  if q = 1 then C^n.primeFactors.card else
  if q ∈ n.primeFactors then C^(n.primeFactors.card-1) else 0

theorem binomial_single (x : ℝ) (h : 0 ≤ x) (m : ℕ) :
    x^m + m*x^(m-1) ≤ (x+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (x+1),mul_add,mul_one]
    have b := mul_le_mul_of_nonneg_right ih h
    have a := pow_le_pow_left₀ h (le_add_of_nonneg_right zero_le_one : x ≤ x+1) m
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ] at *
      linarith

theorem copies_sum (h : 10000 ≤ H) (n : ℕ) (S : Finset ℕ) :
    ∑ q ∈ S, controlCopies H n q ≤ copies H n := by
  let C := (Fintype.card (ControlIndex H):ℝ)*3+1
  have v : 0 ≤ C := by unfold C; positivity
  have a : C+1 ≤ (H:ℝ)*3+1 := by
    simp only [C,ControlIndex,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (show 2 ≤ H by omega),Nat.cast_ofNat]
    linarith
  have e (q : ℕ) : controlCopies H n q =
      (if q = 1 then C^n.primeFactors.card else 0) +
      (if q ∈ n.primeFactors then C^(n.primeFactors.card-1) else 0) := by
    by_cases b : q = 1
    · simp [b,controlCopies,C,Nat.not_prime_one]
    simp [b,controlCopies,C]
  simp_rw [e,sum_add_distrib]
  rw [sum_ite_eq',← sum_filter,sum_const,nsmul_eq_mul]
  refine le_trans ?_ ((binomial_single C v _).trans (pow_le_pow_left₀ (by positivity) a
    n.primeFactors.card))
  apply add_le_add
  · split <;> simp [pow_nonneg v]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun q t => (mem_filter.mp t).2))
    (by positivity)
end
end Explicit.Design
