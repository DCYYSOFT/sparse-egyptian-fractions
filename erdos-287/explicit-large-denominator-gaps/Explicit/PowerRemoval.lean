import Explicit.SwitchRoom
namespace Explicit.Distribution
open Real Finset LargeGaps SieveBound Perron ArithmeticFunction
noncomputable section
variable {H M : ℕ} {l u : ℝ}
theorem remove_powers (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (x : PrimitiveChar) :
    ‖primeInterval x l u‖ ≤ ‖probeAt ⌊l⌋₊ ⌊u⌋₊ vonMangoldt x‖ + 4*√u*Real.log u := by
  let f := twisted x.χ
  have e : probeAt ⌊l⌋₊ ⌊u⌋₊ vonMangoldt x =
      (∑ n ∈ Ioc 0 ⌊u⌋₊, f n) - ∑ n ∈ Ioc 0 ⌊l⌋₊, f n := by
    rw [← sum_Ioc_consecutive f (Nat.zero_le _) (Nat.floor_mono s.ord),add_sub_cancel_left,
      probeAt,block]
    exact sum_congr rfl fun n _ => by simp [f,twisted,afVal,PrimitiveChar.val,mul_comm]
  have w := switch_range h m s
  have p : 1 ≤ l := Nat.floor_pos.mp (w.1.trans_le w.2.1)
  have d (T : ℝ) (a : 1 ≤ T) (b : T ≤ u) :
      ‖(∑ n ∈ Ioc 0 ⌊T⌋₊, f n) - primeSum x.χ T‖ ≤ 2*√u*Real.log u := by
    refine (prime_diff x.χ T).trans ((le_abs_self _).trans
      ((Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log a).trans ?_))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt b) (by norm_num))
      (log_le_log (by linarith) b) (Real.log_nonneg a) (by positivity)
  rw [primeInterval,e]
  have a := d u (p.trans s.ord) le_rfl
  have b := d l p s.ord
  generalize (∑ n ∈ Ioc 0 ⌊u⌋₊, f n) = U at a ⊢
  generalize (∑ n ∈ Ioc 0 ⌊l⌋₊, f n) = L at b ⊢
  rw [show primeSum x.χ u - primeSum x.χ l =
      (U-L)+((L-primeSum x.χ l)-(U-primeSum x.χ u)) by ring]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  linarith
end
end Explicit.Distribution
