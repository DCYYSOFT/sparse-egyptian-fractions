import LargeGaps.PowerTail
namespace LargeGaps.PrimitiveChar
open Finset Filter ArithmeticFunction
noncomputable section

theorem mangoldt_bessel :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (I : Finset PrimitiveChar) (R : ℕ),
      R^16 ≤ N → (∀ x ∈ I, x.q ≤ R) → ∀ z : ℕ → ℂ,
      (∀ n ∈ Ioc N (2*N), ‖z n‖ ≤ vonMangoldt n) →
      (∑ x ∈ I, ‖∑ n ∈ Ioc N (2*N), z n*x.val n‖^2) ≤ C*(N:ℝ)^2 := by
  obtain ⟨C,hc,p⟩ := prime_bessel
  refine ⟨2*C+2,by positivity,?_⟩
  filter_upwards [p,tail_square,eventually_ge_atTop 2] with N prime tail hn I R hr h z ub
  let f := fun n : ℕ => if n.Prime then z n else 0
  have hf (n : ℕ) (m : n ∈ Ioc N (2*N)) : ‖f n‖ ≤ 2*Real.log N := by
    have l := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
    unfold f
    split
    · apply ((ub n m).trans vonMangoldt_le_log).trans
      have d := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ N by exact_mod_cast hn)
      have a := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast (by have := (mem_Ioc.mp m).1; omega : 0 < n))
        (Nat.cast_le (α := ℝ) |>.mpr (mem_Ioc.mp m).2)
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at a
      linarith
    · rw [norm_zero]; positivity
  have eq := prime I R hr h f (fun n _ s => ite_eq_right s) hf
  let S := Ioc N (2*N)
  let T := 2*Real.sqrt (2*N)*Real.log (2*N)
  have err (x : PrimitiveChar) : ‖∑ n ∈ S with ¬n.Prime, z n*x.val n‖ ≤ T := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (nonprime_sum hn)
    apply sum_le_sum
    intro n m
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (x.bound _)).trans (ub n (mem_filter.mp m).1)
  have le (x : PrimitiveChar) :
      ‖∑ n ∈ S, z n*x.val n‖^2 ≤ 2*‖∑ n ∈ S, f n*x.val n‖^2 + 2*T^2 := by
    have e : ∑ n ∈ S, f n*x.val n = ∑ n ∈ S with n.Prime, z n*x.val n := by
      simp only [f,ite_mul,zero_mul,sum_filter]
    rw [e,← sum_filter_add_sum_filter_not S Nat.Prime (fun n => z n*x.val n)]
    apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add le_rfl (err x))) 2).trans
    exact by nlinarith [sq_nonneg (‖∑ n ∈ S with n.Prime, z n*x.val n‖-T)]
  apply (sum_le_sum (fun x _ => le x)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_left_comm (I.card:ℝ)]
  have k : (I.card:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast count h
  have t : (I.card:ℝ)*T^2 ≤ (N:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right k (sq_nonneg _)).trans (tail R hr)
  unfold S
  linarith
end
end LargeGaps.PrimitiveChar
