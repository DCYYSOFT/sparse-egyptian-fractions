import LargeGaps.TransferAP
namespace LargeGaps
open Filter Finset
noncomputable section

theorem totient_lower_real {q : ℕ} (_hq : 0 < q) :
    (q:ℝ) ≤ q.totient * (2:ℝ)^q.primeFactors.card := by
  have t := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at t
  rw [t,mul_assoc,← prod_const,← prod_mul_distrib]
  apply le_mul_of_one_le_right (Nat.cast_nonneg _)
  apply one_le_prod₀
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  rw [← one_div]
  have u : 1/(p:ℝ) ≤ 1/2 := by gcongr
  linarith

namespace Design
variable {h : ℕ} {L : Lines (Fin h)} {a b δ : ℝ} (D : Design L a b δ)
include D in
theorem count_theta (i : Fin h) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N → ∀ x : ℕ,
      0 ≤ residueTheta L i a b N (modulus D.w*q) x ∧
      residueTheta L i a b N (modulus D.w*q) x ≤ (b-a+2)*N/q * (2*Real.log N) := by
  filter_upwards [L.value_size D.left (D.left.trans D.room),eventually_gt_atTop 1]
    with N sz hn q hq le x
  have p := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have u := (abs_le.mp (window_count D.left.le D.room.le N
    (Nat.mul_pos (modulus_pos D.w) hq) x)).2
  let S := (window a b N).filter (fun n => n ≡ x [MOD modulus D.w*q])
  have bnd : (S.card:ℝ) ≤ (b-a+2)*N/q := by
    have e : (b-a)*N/(↑(modulus D.w*q):ℝ) ≤ (b-a)*N/q := by
      apply div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr D.room.le) (by positivity))
        (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (modulus_pos _)))
    have v : (2:ℝ) ≤ 2*N/q := by
      rw [le_div_iff₀ (by positivity)]
      gcongr
    change (S.card:ℝ) - _ ≤ 2 at u
    rw [add_mul,add_div]
    linarith
  constructor
  · apply sum_nonneg
    intro n m
    rw [logPrime]
    split
    · exact Real.log_nonneg (by exact_mod_cast (sz n (mem_filter.mp m).1 i).1)
    · exact le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right bnd (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro n m
  rw [logPrime]
  split
  · have r := sz n (mem_filter.mp m).1 i
    have y := Real.log_le_log (show 0 < (L.eval n i:ℝ) by exact_mod_cast r.1)
      (Nat.cast_le (α := ℝ) |>.mpr r.2)
    simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using y
  · positivity
end Design
end
end LargeGaps
