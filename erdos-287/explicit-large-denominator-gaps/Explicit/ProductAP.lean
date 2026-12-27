import Explicit.PacketSum
namespace Explicit.Products
open Real Distribution LargeGaps Finset SieveBound
open scoped Classical ComplexConjugate
noncomputable section
variable {H M F q p r : ℕ} {l u : ℝ} {ws : List Window}

def err (N p F : ℕ) (l u : ℝ) (ws : List Window) (q : ℕ) :=
  N * exp (-Z N) * (4^q.primeFactors.card/q) +
  ((F*q).totient:ℝ)⁻¹ * ∑ x ∈ family N p,
    if x.q ∣ F*q then ‖probeAt ⌊l⌋₊ ⌊u⌋₊ (coeff ws) x‖ else 0

theorem err_nn (N p F : ℕ) (l u : ℝ) (ws : List Window) (q : ℕ) :
    0 ≤ err N p F l u ws q := by
  exact add_nonneg (by positivity) (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => by split <;> positivity))

theorem product_ap (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (g : ∀ w ∈ ws, valid (scale M) w) (len : ws.length ≤ 2*10^70)
    (v : F*q ∈ Icc 1 (maxLevel (scale M))) (c : p.Coprime (F*q))
    (a : r.Coprime (F*q)) (b : (F:ℝ) ≤ exp (log (scale M)/10^70))
    (sf : Squarefree q) (k : F.Coprime q) :
    |along l u (F*q) r (coeff ws) - (∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, coeff ws n)/(F*q).totient| ≤
      err (scale M) p F l u ws q := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_natCast,decompose (scale M) p,err]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact product_defect h m s g len v c a b sf k
  · rw [norm_div,Complex.norm_natCast,← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    split
    · rw [norm_mul,Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (x.bound _)
    · exact norm_zero.le
end
end Explicit.Products
