import Explicit.SlopeMono
namespace Explicit.Lattice
open Mark Real Finset
noncomputable section
variable {j m r : ℕ} {s : ℝ}

def stepDiff (k : ℕ) (v : SeqR) : SeqR := fun i => v i - v (k+i)

theorem pair_shift (p : 0 < j) (q : 0 < m) (h : 1/101 ≤ s-eps)
    (u : 0 < r) (k : ℕ) :
    m*(m*pair r (stepDiff k (profile j m s)) (stepDiff k (profile j m s))) ≤
      101^2*k := by
  let f := slope j m s
  have y : eps < s := by linarith
  have a (i : ℕ) : 0 ≤ f i := (slope_bound p q y i).1
  have b (i : ℕ) : f i ≤ 101 := (slope_bound p q y i).2.trans (inverse_shift h).2.1
  have c (i : ℕ) : 0 ≤ f i - f (k+i) :=
    sub_nonneg.mpr (slope_mono p q y (Nat.le_add_left _ _))
  have t : ∑ i ∈ range r, (f i - f (k+i)) ≤ k*101 := by
    have g := sum_range_add f k r
    have w := sum_range_add f r k
    rw [add_comm r k] at w
    have d := sum_le_sum (s := range k) (fun i _ => b i)
    rw [sum_const,card_range,nsmul_eq_mul] at d
    rw [sum_sub_distrib]
    linarith only [g,w,d,sum_nonneg (s := range k) (fun i _ => a (r+i))]
  have e : ∑ i ∈ range r, (f i - f (k+i))^2 ≤ k*101*101 := by
    refine le_trans (sum_le_sum (g := fun i => (f i-f (k+i))*101) fun i _ => ?_) ?_
    · exact (sq (f i - f (k+i))).le.trans (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (a (k+i))).trans (b i)) (c i))
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right t (by norm_num)
  rw [pair_identity u,energy,mul_sum,mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (e.trans_eq (by ring))
  intro i _
  simp only [stepDiff,f,slope,← add_assoc]
  ring
end
end Explicit.Lattice
