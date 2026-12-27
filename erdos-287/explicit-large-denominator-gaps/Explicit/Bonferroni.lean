import Explicit.PowerRoom
namespace Explicit.Sieve
open Finset Real
noncomputable section
variable {T W : Finset ℕ} {H : ℕ} {X : ℝ} {w : ℕ → ℝ} {E : ℕ → ℕ → ℝ}
theorem signs (w : ℕ → ℝ) (S : Finset ℕ) :
    ∏ i ∈ S, -w i = (-1:ℝ)^S.card * ∏ i ∈ S, w i := by
  simp_rw [show ∀ i, -w i = (-1)*w i by simp,prod_mul_distrib,prod_const]

theorem transfer (h : ∀ S ⊆ T,
    |(∑ n ∈ W, ∏ i ∈ S, E n i) - X*(∏ i ∈ S, w i)| ≤ (H:ℝ)^S.card) (r : ℕ) :
    X * partialProduct T w r - (∑ S ∈ T.powerset, if S.card < r then (H:ℝ)^S.card else 0) ≤
      ∑ n ∈ W, partialProduct T (E n) r := by
  unfold partialProduct
  rw [mul_sum,← sum_sub_distrib,sum_comm (s := W)]
  apply sum_le_sum
  intro S m
  by_cases t : S.card < r
  · simp only [ite_eq_left t,signs,← mul_sum]
    have a := h S (mem_powerset.mp m)
    have b := (abs_le.mp (show |(-1:ℝ)^S.card *
        ((∑ n ∈ W, ∏ i ∈ S, E n i) - X*(∏ i ∈ S, w i))| ≤ (H:ℝ)^S.card by
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact a)).1
    linarith only [b]
  · simp [t]

theorem many (p : 10000 ≤ H) (c : T.card ≤ 2*H^4) (b : (H:ℝ)^(52*H) ≤ X)
    (u : ∀ n ∈ W, ∀ i ∈ T, 0 ≤ E n i ∧ E n i ≤ 1)
    (v : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1/2) (a : ∑ i ∈ T, w i ≤ 2*H)
    (h : ∀ S ⊆ T, |(∑ n ∈ W, ∏ i ∈ S, E n i) - X*(∏ i ∈ S, w i)| ≤ (H:ℝ)^S.card) :
    (H:ℝ) < ∑ n ∈ W, ∏ i ∈ T, (1-E n i) := by
  have m : 0 < H := by omega
  have q := (transfer h (10*H)).trans (sum_le_sum fun n hn => bonferroni (u n hn) H)
  have t := mul_le_mul b (sieve_main m v a) (by positivity) (le_trans (by positivity) b)
  linarith only [q,t,error_sum m c,error_power p]
end
end Explicit.Sieve
