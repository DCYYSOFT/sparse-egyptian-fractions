import Explicit.Alternating
namespace Explicit.Mark
open Real Finset Products
noncomputable section
variable {α : Type*} {j : ℕ} {s ε : ℝ} {S : Finset α} {x y : α → ℝ}

theorem alt_bound (p : 0 < j) (h : eps < s) (a : ∀ i ∈ S, 0 ≤ x i) :
    |alt j s S x| ≤ 2^S.card := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq ?_)
  · intro T i
    have r := ramp_range p h (sum_nonneg (fun k v => a k (mem_powerset.mp i v)))
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg r.1]
    exact r.2
  · rw [sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

theorem alt_diff (p : 0 < j) (h : 1/101 ≤ s-eps) (e : 0 ≤ ε)
    (a : ∀ i ∈ S, |x i-y i| ≤ ε) :
    |alt j s S x-alt j s S y| ≤ 2^S.card*(101*(S.card*ε)) := by
  unfold alt
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 101*(S.card*ε)) ?_).trans_eq ?_)
  · intro T i
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    refine (ramp_lipschitz p h _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun k v => a k (mem_powerset.mp i v))).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (mem_powerset.mp i))) e
  · rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

theorem alt_mesh (g : Mesh) (p : 0 < j) (h : 1/101 ≤ s-eps) (a : ∀ i ∈ S, 0 ≤ x i)
    (e : (S.card:ℝ) ≤ 2*10^70) :
    |alt j s S x-alt j s S (g.snap ∘ x)| ≤ exp (-(10:ℝ)^199) := by
  have b (i : α) (t : i ∈ S) : |x i - (g.snap ∘ x) i| ≤ exp (-(10:ℝ)^200) := by
    have q := g.near _ (a i t)
    rw [Function.comp_apply,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr q.1)]
    exact q.2
  refine (alt_diff p h (exp_pos _).le b).trans ?_
  have r : (2:ℝ)^S.card ≤ exp (10^72) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow]
    exact (mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : log 2 ≤ 1)).trans (by linarith)
  have v : 101*(S.card:ℝ) ≤ exp (10^73) := by linarith [add_one_le_exp ((10:ℝ)^73)]
  rw [← mul_assoc 101]
  refine (mul_le_mul r (mul_le_mul_of_nonneg_right v (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  norm_num
end
end Explicit.Mark
