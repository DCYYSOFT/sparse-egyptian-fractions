import LargeGaps.SwitchCost
namespace LargeGaps
open scoped SchwartzMap
noncomputable section

theorem small_cost (ψ : 𝓢(ℝ,ℂ)) {C K : ℝ} (cp : 0 ≤ C) (kp : 0 ≤ K)
    {s X : ℕ} (p : 0 < s) (xp : 0 < X) (r : (s:ℝ)^4 ≤ logSize X)
    (t : logSize (switchAt X)^6 ≤ logSize X) :
    (blockCost ψ X (switchAt X) ((s^16:ℕ)*Real.log (switchAt X)^2) 2 +
      K*((s^16:ℕ):ℝ)^3*(X/switchAt X:ℕ)*logSize X*Real.log X^2) +
    (blockCost ψ X X C C + 2*blockCost ψ X ((s^16)^18) ((s^16:ℕ)*16) C) ≤
    ((waveCost ψ*2+K)+(waveCost ψ*C*C+2*(waveCost ψ*16*C)))*(X*logSize X*(s:ℝ)^15) := by
  have w := waveCost_nn ψ
  have l := logSize_one X
  have sp : (1:ℝ) ≤ s := by exact_mod_cast p
  have sp' := one_le_pow₀ (n := 15) sp
  obtain ⟨u,v⟩ := switch_save p r t
  rw [add_mul (waveCost ψ*2+K),add_mul (waveCost ψ*2) K,add_mul (waveCost ψ*C*C)]
  apply add_le_add (add_le_add (short_cost ψ (by norm_num) (switch_pos X) u) ?_) (add_le_add ?_ ?_)
  · have a : (X:ℝ) ≤ X*logSize X*s^15 :=
      (le_mul_of_one_le_right (by positivity) l).trans (le_mul_of_one_le_right (by positivity) sp')
    push_cast
    convert mul_le_mul_of_nonneg_left ((switch_far xp r).trans a) kp using 1
    ring
  · apply (block_cost ψ X X cp cp).trans
    convert mul_le_mul_of_nonneg_left sp' (by positivity : 0 ≤ waveCost ψ*C*C*(X*logSize X)) using 1 <;> ring
  · rw [mul_assoc 2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (block_cost ψ X _ (by positivity) cp).trans
    push_cast
    convert mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ waveCost ψ*16*C*X) using 1 <;> ring
end
end LargeGaps
