import LargeGaps.OddCross
namespace LargeGaps.PrimitiveChar
open Finset Filter
open scoped ComplexConjugate Topology
noncomputable section

theorem gram_small :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, R^16 ≤ N →
      (R:ℝ)^2*((N:ℝ)^(1/2:ℝ)*(4*(R:ℝ)^2))*Real.log N ≤ N := by
  have z := (polylog_zero (by norm_num : (3/4:ℝ)<1) 1).const_mul 4
  rw [mul_zero] at z
  filter_upwards [z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop 1]
    with N a hn R hr
  have p : (0:ℝ) < N := by positivity
  have l := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  rw [pow_one,← mul_div_assoc,div_lt_one p] at a
  have r : (R:ℝ)^4 ≤ (N:ℝ)^(1/4:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    rw [← pow_mul,← Real.rpow_mul_natCast p.le]
    norm_num
    exact_mod_cast hr
  calc
    _ = 4*((N:ℝ)^(1/2:ℝ)*(R:ℝ)^4*Real.log N) := by ring
    _ ≤ 4*((N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ)*Real.log N) := by gcongr
    _ ≤ _ := by rw [← Real.rpow_add p,show (1/2:ℝ)+1/4 = 3/4 by norm_num]; exact a.le

theorem prime_gram :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (I : Finset PrimitiveChar) (R : ℕ),
      R^16 ≤ N → (∀ x ∈ I, x.q ≤ R) → ∀ z : ℕ → ℂ,
      (∑ x ∈ I, ‖∑ n ∈ Ioc N (2*N), (oddWeight N n:ℂ)*z n*x.val n‖^2) ≤
        ((C+1)*N/Real.log N)*(∑ n ∈ Ioc N (2*N), oddWeight N n*‖z n‖^2) := by
  obtain ⟨C,hc,t⟩ := odd_total
  refine ⟨C,hc,?_⟩
  filter_upwards [t,odd_cross,gram_small,eventually_gt_atTop 1] with N ht co u hn I R hr h z
  have l := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  let A := ∑ n ∈ Ioc N (2*N), oddWeight N n
  let B := (N:ℝ)^(1/2:ℝ)*(4*(R:ℝ)^2)
  have ap : 0 ≤ A := sum_nonneg fun _ _ => odd_nonneg _ _
  have bp : 0 ≤ B := by unfold B; positivity
  have diag (x : PrimitiveChar) (_ : x ∈ I) :
      ‖gramEntry (Ioc N (2*N)) (oddWeight N) val x x‖ ≤ A := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (odd_nonneg _ _),
      norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_right (odd_nonneg _ _)
      ((mul_le_of_le_one_left (norm_nonneg _) (x.bound _)).trans (x.bound _))
  have off (x : PrimitiveChar) (hx : x ∈ I) (y : PrimitiveChar) (hy : y ∈ I) (ne : x ≠ y) :
      ‖gramEntry (Ioc N (2*N)) (oddWeight N) val x y‖ ≤ B := by
    have : NeZero (x.q*y.q) := ⟨(Nat.mul_pos x.pos y.pos).ne'⟩
    have m := co (x.cross y) (x.cross_ne y ne)
    simp only [cross_val,Nat.cast_mul] at m
    apply m.trans
    unfold B
    rw [sq]
    gcongr
    · exact h x hx
    · exact h y hy
  apply (weighted_bessel I _ _ _ ap bp (fun _ _ => odd_nonneg _ _) diag off z).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => mul_nonneg (odd_nonneg _ _) (sq_nonneg _))
  have c : (I.card:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast count h
  rw [le_div_iff₀ l,add_mul,add_mul,one_mul]
  exact add_le_add ht ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c bp) l.le).trans (u R hr))
end
end LargeGaps.PrimitiveChar
