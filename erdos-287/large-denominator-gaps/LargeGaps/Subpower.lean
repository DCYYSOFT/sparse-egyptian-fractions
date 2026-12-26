import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
namespace LargeGaps
open Finset Filter

private theorem local_subpower {ε : ℝ} (he : 0 < ε) :
    ∃ (M : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ a : ℕ,
    (a:ℝ)+1 ≤ (if p < M then C else 1) * ((p:ℝ)^a)^ε := by
  have lim := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (lim.eventually (eventually_ge_atTop 2))
  let u := (2:ℝ)^ε-1
  have hu : 0 < u := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) he
    simpa [u,sub_pos] using h
  let C := 1+1/u
  have hc : 1 ≤ C := by unfold C; linarith [one_div_pos.mpr hu]
  refine ⟨M,C,hc,?_⟩
  intro p hp a
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pn : (0:ℝ) ≤ p := by positivity
  rw [← Real.rpow_natCast_mul pn,mul_comm (a:ℝ),Real.rpow_mul_natCast pn]
  split
  · have grow : 1+u ≤ (p:ℝ)^ε := by
      unfold u
      rw [add_sub_cancel]
      exact Real.rpow_le_rpow (by norm_num) p2 he.le
    have h := (one_add_mul_le_pow (show -2 ≤ u by linarith) a).trans
      (pow_le_pow_left₀ (by linarith) grow a)
    have eq : C*u = u+1 := by
      unfold C
      rw [add_mul,one_mul,one_div,inv_mul_cancel₀ hu.ne']
    apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0 ≤ C by linarith))
    linarith [congrArg (fun x : ℝ => (a:ℝ)*x) eq, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hu.le]
  · rename_i h
    rw [one_mul]
    have a2 : (a:ℝ)+1 ≤ 2^a := by
      exact_mod_cast (show a+1 ≤ 2^a from Nat.lt_two_pow_self)
    exact a2.trans (pow_le_pow_left₀ (by norm_num) (hM p (le_of_not_gt h)) a)

theorem divisor_subpower {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^ε := by
  obtain ⟨M,C,hC,localBound⟩ := local_subpower he
  have cp : 0 < C := by linarith
  refine ⟨C^M,one_le_pow₀ hC,?_⟩
  intro n hn
  let a := n.factorization
  have bound (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
      (∏ p ∈ S, ((a p:ℝ)+1)) ≤
      C^(S.filter (· < M)).card * ((∏ p ∈ S, (p:ℝ)^(a p))^ε) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      have h := localBound p (hS p (mem_insert_self _ _)) (a p)
      have k := ih (fun i hi => hS i (mem_insert_of_mem hi))
      rw [prod_insert hp,prod_insert hp,Real.mul_rpow (by positivity)
        (prod_nonneg fun _ _ => by positivity)]
      apply (mul_le_mul h k (prod_nonneg fun _ _ => by positivity)
        (by split <;> positivity)).trans
      have np : p ∉ S.filter (· < M) := fun e => hp (mem_filter.mp e).1
      rw [filter_insert]
      split <;> simp_all only [ite_true,ite_false,card_insert_of_notMem np,pow_succ] <;>
        apply le_of_eq <;> ring
  have h := bound n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have prod : ∏ p ∈ n.primeFactors, (p:ℝ)^(a p) = n := by
    exact_mod_cast (show ∏ p ∈ n.primeFactors, p^(a p) = n by
      simpa [Finsupp.prod,a] using Nat.prod_factorization_pow_eq_self hn.ne')
  rw [prod] at h
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_right₀ hC
  exact (card_le_card (show n.primeFactors.filter (· < M) ⊆ range M from
    fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le
end LargeGaps
