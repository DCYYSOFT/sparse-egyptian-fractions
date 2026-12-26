import LargeGaps.PrimeTest
namespace LargeGaps.Design
open Filter Finset Lines
open scoped Topology
noncomputable section
variable {h : ℕ} {L : Lines (Fin h)} {a b δ u : ℝ} (D : Design L a b δ)

def weightedErrors (h : ℕ) (δ : ℝ) (E : ℕ → ℕ → ℝ) (N : ℕ) :=
  ∑ q ∈ Icc 1 ⌊(N:ℝ)^(2*δ)⌋₊, ((multBase (Fin (h-1)):ℝ)+1)^q.primeFactors.card * E N q

theorem prime_error (i : Fin h) (E : ℕ → ℕ → ℝ)
    (he : ∀ᶠ N in atTop, (∀ q, 0 ≤ E N q) ∧ D.controls i N (E N))
    (lim : Tendsto (fun N : ℕ => weightedErrors h δ E N * Real.log N ^ (h-1) / N)
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (D.primeLog i N - D.primeMain N) *
      Real.log N ^ (h-1) / N) atTop (𝓝 0) := by
  obtain ⟨K,_,bound⟩ := tensor_bound _ _ (D.narrow_part 1)
  have t := lim.const_mul (K^2)
  rw [mul_zero] at t
  apply squeeze_zero_norm' _ t
  have sc := D.screen.restrictTo (remain i)
  filter_upwards [he,eventually_gt_atTop 1,sc.isolated_eventually D.left (D.left.trans D.room)]
    with N hN hn hi
  have v := test_error hi (fun n => logPrime (L.eval n i)) bound (D.narrow_part 1) hn true
    ((b-a)*N/(modulus D.w).totient) (E N) hN.1 (D.test_control i hN.2)
  have p := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.log N ^ (h-1)),
    abs_of_nonneg (show 0 ≤ (N:ℝ) by positivity),prime_test,primeMain]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right v
    (pow_nonneg p.le (h-1))) (Nat.cast_nonneg N)).trans
  unfold weightedErrors
  exact le_of_eq (by ring)
end
end LargeGaps.Design
