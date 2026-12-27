import Explicit.ProductRough
namespace Explicit.Products
open Real Distribution LargeGaps Finset
noncomputable section
variable {N p F q r l u d : ℕ} {A D : ℝ}

structure Context (N p F q r l u : ℕ) (A D : ℝ) (z : ℕ → ℝ) : Prop where
  pos : 0 < F*q
  bound : F*q ≤ maxLevel N
  clear : p.Coprime (F*q)
  unit : r.Coprime (F*q)
  sq : Squarefree q
  cop : F.Coprime q
  ord : l ≤ u
  wide : F*q ≤ u
  nn : 0 ≤ A
  dp : 0 < D
  coeff : ∀ n ∈ Ioc l u, |z n| ≤ A
  nonzero : ∀ n ∈ Ioc l u, z n ≠ 0 → n.Coprime F ∧ (n.gcd q ≠ 1 → D ≤ n.gcd q)

variable {z : ℕ → ℝ} (s : Context N p F q r l u A D z)
include s

theorem Context.crt (a : d ∣ q) :
    ∃ y : ℕ, ∀ n ∈ Ioc l u, n.gcd q = d →
      |z n| * ‖defect N p r (F*q) n‖ ≤
        if n ≡ y [MOD F*q] then A * (2^q.primeFactors.card/D) else 0 := by
  have g : d*(F*(q/d)) = F*q := by rw [mul_left_comm,Nat.mul_div_cancel' a]
  have h : d.Coprime (F*(q/d)) := (s.cop.symm.of_dvd_left a).mul_right
    (Nat.coprime_of_squarefree_mul (by rw [Nat.mul_div_cancel' a];exact s.sq))
  have t := s.nn
  have p' := s.dp
  refine ⟨Nat.chineseRemainder h 0 r,?_⟩
  intro n v e
  by_cases j : z n = 0
  · rw [j,abs_zero,zero_mul];split <;> positivity
  obtain ⟨b,k⟩ := s.nonzero n v j
  by_cases i : n.gcd q = 1
  · rw [no_defect s.bound s.clear s.unit (b.mul_right i) s.pos,norm_zero,mul_zero]
    split <;> positivity
  rw [reduce_defect s.bound s.clear s.unit b s.sq e s.pos (e ▸ i) s.cop]
  split
  · rename_i w
    have y : n ≡ (Nat.chineseRemainder h 0 r).val [MOD F*q] := by
      rw [← g]
      exact Nat.chineseRemainder_modEq_unique h
        (Nat.modEq_zero_iff_dvd.mpr (e ▸ Nat.gcd_dvd_left _ _)) w
    rw [ite_eq_left y]
    have f : D ≤ d := e ▸ k i
    have m := card_le_card (Nat.primeFactors_mono a (Nat.pos_of_mul_pos_left s.pos).ne')
    exact mul_le_mul (s.coeff n v) ((phi_cost d).trans
      ((div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) m) (Nat.cast_nonneg d)).trans (div_le_div_of_nonneg_left (by positivity) p' f))) (by positivity) t
  · rw [mul_zero];split <;> positivity
end
end Explicit.Products
