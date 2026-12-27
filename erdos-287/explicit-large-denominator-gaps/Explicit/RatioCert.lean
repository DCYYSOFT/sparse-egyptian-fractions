import Explicit.IntChecks
namespace Explicit.Lattice.Rays
open Mark Real
noncomputable section
variable {i k : Entry}
def approxRatio (i : Entry) : ℝ := (codeAt i:ℝ)/10^18

theorem ratio_cert (a : 5 ≤ i.val) :
    Close 2 (2/10^18) (ratio i) (approxRatio i) := by
  obtain ⟨h,u,v⟩ := log_checks i a
  have e : |ratio i-approxRatio i| ≤ 2/10^18 := by
    have t := h.bound
    push_cast at t
    rw [ratio,lower,upper,div_div_div_cancel_right₀ (by norm_num : (10000:ℝ) ≠ 0)]
    exact t
  have x : (0:ℝ) ≤ codeAt i := by exact_mod_cast u
  have y : (codeAt i:ℝ) ≤ 10^18 := by exact_mod_cast v
  refine ⟨?_,?_,e⟩ <;> unfold approxRatio at * <;> rw [abs_le] <;>
    constructor <;> linarith [abs_le.mp e]

theorem plain_cert (a : i.val < 5) (b : k.val < 5) :
    |plainValue i k-entry i k| ≤ 1/10^10 := by
  have d : (0:ℝ) < den4 i k := by exact_mod_cast den_pos i k
  have h : |10^10*(num4 i k:ℝ)-entryInt i k*(den4 i k:ℝ)| ≤ (den4 i k:ℝ) := by
    exact_mod_cast plain_checks i k a b
  rw [num_cast,entry,show (10000000000:ℝ) = 10^10 by norm_num,
    div_sub_div _ _ d.ne' (by norm_num : (10:ℝ)^10 ≠ 0),abs_div,
    abs_of_pos (by positivity : (0:ℝ) < den4 i k*10^10),div_le_iff₀ (by positivity),
    mul_comm (num4 i k:ℝ),mul_comm (den4 i k:ℝ) (entryInt i k:ℝ)]
  exact h.trans_eq (by ring)

def approxDouble (i k : Entry) :=
  approxRatio i*(diagonal i k*plainValue i k+approxRatio k*plainValue i k)

theorem double_error (a : 5 ≤ i.val) (b : 5 ≤ k.val) :
    |doubleValue i k-approxDouble i k| ≤ 1/10^10 := by
  have d : (0:ℝ) < den4 i k := by exact_mod_cast den_pos i k
  have h : |plainValue i k| ≤ 10^6 := by
    rw [num_cast,abs_div,abs_of_pos d,div_le_iff₀ d]
    exact_mod_cast (joint_checks i k a b).1
  have g : Close (10^6) 0 (plainValue i k) (plainValue i k) := ⟨h,h,by simp⟩
  have v : Close 1 0 (diagonal i k) (diagonal i k) := by
    unfold diagonal;split <;> constructor <;> norm_num
  exact ((ratio_cert a).mul ((v.mul g).add ((ratio_cert b).mul g))).gap.trans (by norm_num)
end
end Explicit.Lattice.Rays
