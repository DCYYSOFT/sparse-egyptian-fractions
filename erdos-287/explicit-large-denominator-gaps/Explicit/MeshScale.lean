import Explicit.GridNear
namespace Explicit
open Real Finset
noncomputable section

theorem label_ceiling : (labels:ℝ) ≤ exp 2800000 := by
  rw [← log_le_log_iff (Nat.cast_pos.mpr labels_pos) (exp_pos _),log_exp]
  have e : log labels = (2800000:ℝ)*log 2 := by
    unfold labels
    rw [Nat.cast_pow,log_pow]
    push_cast
    rfl
  rw [e]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

namespace Scales
variable {Ω : Type*} {W : Weights Ω} {k : ℕ} (S : Scales W k)

theorem mesh_mass :
    W.mass ≤ k*S.J ∧ W.mass ≤ (k:ℝ)^2*S.K := by
  have t : W.mass ≤ 2*S.I :=
    (div_le_iff₀ S.ip).mp (by linarith [(abs_le.mp S.norm).2])
  have z := S.size
  rw [← mul_div_assoc,le_div_iff₀ S.ip] at z
  have h : 2*S.I ≤ k*S.J := by linarith [S.ip]
  refine ⟨t.trans h,t.trans ?_⟩
  have b : S.J^2 ≤ 2*(S.K*S.I) := by
    have a := (le_div_iff₀ (pow_pos S.jp 2)).mp
      (show 1/2 ≤ S.K*S.I/S.J^2 by linarith [(abs_le.mp S.corr).1])
    linarith
  apply le_of_mul_le_mul_right _ S.ip
  have j := pow_le_pow_left₀ (by linarith [S.ip] : 0 ≤ 2*S.I) h 2
  linarith only [j,mul_le_mul_of_nonneg_left b (sq_nonneg (k:ℝ))]

theorem mesh_cost (a : (k:ℝ) ≤ exp 2800000) {R : ℝ} (h : R = S.J ∨ R = S.K) :
    10^50*(W.mass*exp (-(10:ℝ)^190)) ≤ R := by
  have b : W.mass ≤ exp 5600000*R := by
    rcases h with rfl|rfl
    · exact S.mesh_mass.1.trans (mul_le_mul_of_nonneg_right
        (a.trans (exp_le_exp.mpr (by norm_num))) S.jp.le)
    · refine S.mesh_mass.2.trans (mul_le_mul_of_nonneg_right ?_ S.kp.le)
      rw [sq]
      exact (mul_self_le_mul_self (by positivity) a).trans_eq (by rw [← exp_add];norm_num)
  have p : 0 < R := h.elim (fun t => t.symm ▸ S.jp) (fun t => t.symm ▸ S.kp)
  have c : (10:ℝ)^50 ≤ exp (10^51) := by linarith [add_one_le_exp ((10:ℝ)^51)]
  have g := (mul_le_mul_of_nonneg_right c (exp_pos (5600000 + -(10:ℝ)^190)).le)
  rw [← exp_add] at g
  have z := g.trans (exp_le_one_iff.mpr (by norm_num))
  rw [exp_add] at z
  linarith only [mul_le_mul_of_nonneg_right b (exp_pos (-(10:ℝ)^190)).le,
    mul_le_mul_of_nonneg_right z p.le]
end Scales
end
end Explicit
