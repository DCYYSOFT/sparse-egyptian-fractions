import Explicit.RepeatTest
namespace Explicit.Products
open Real Finset
noncomputable section
structure Mesh where
  den : ℕ
  pos : 0 < den
  aligned : 10^70 ∣ den
  fine : exp (10^200) ≤ den
  small : (den:ℝ) ≤ exp (10^201)

theorem mesh_exists : Nonempty Mesh := by
  let X := exp ((10:ℝ)^200)
  have x : 1 ≤ X := one_le_exp (by positivity)
  have p : 0 < ⌈X⌉₊ := Nat.ceil_pos.mpr (by linarith)
  refine ⟨⟨10^70*⌈X⌉₊,Nat.mul_pos (by positivity) p,dvd_mul_right _ _,?_,?_⟩⟩
  · exact (Nat.le_ceil X).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have j := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
    have r : 2*10^70 ≤ exp ((10:ℝ)^200) := by linarith [add_one_le_exp ((10:ℝ)^200)]
    refine le_trans (b := X*X) ?_ ?_
    · have e : (⌈X⌉₊:ℝ) ≤ 2*X := by linarith only [x,j]
      refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 10^70)).trans ?_
      rw [← mul_assoc,mul_comm _ (2:ℝ)]
      exact mul_le_mul_of_nonneg_right r (by unfold X;positivity)
    · unfold X
      rw [← exp_add,exp_le_exp]
      norm_num

namespace Mesh
variable (g : Mesh)
def index (x : ℝ) := ⌈x*g.den⌉₊
def right (i : ℕ) := (i:ℝ)/g.den
def snap (x : ℝ) := g.right (g.index x)
def cells := Ioc (g.den/10^70) (2*g.den)

theorem dp : (0:ℝ) < g.den := by exact_mod_cast g.pos

theorem index_le (i : ℕ) (x : ℝ) : g.index x ≤ i ↔ x ≤ g.right i := by
  rw [index,Nat.ceil_le,right,le_div_iff₀ g.dp]

theorem snap_le (i : ℕ) (x : ℝ) : g.snap x ≤ g.right i ↔ x ≤ g.right i := by
  rw [← g.index_le i x,snap,right,right,div_le_div_iff_of_pos_right g.dp,Nat.cast_le]

theorem near (x : ℝ) (p : 0 ≤ x) :
    x ≤ g.snap x ∧ g.snap x-x ≤ exp (-(10:ℝ)^200) := by
  refine ⟨(g.index_le _ _).mp le_rfl,?_⟩
  rw [exp_neg]
  refine le_trans (b := 1/(g.den:ℝ)) ?_ ?_
  · rw [snap,right,sub_le_iff_le_add,div_le_iff₀ g.dp,add_mul,div_mul_cancel₀ _ g.dp.ne',index]
    linarith [Nat.ceil_lt_add_one (mul_nonneg p g.dp.le)]
  · rw [← one_div];exact one_div_le_one_div_of_le (exp_pos _) g.fine
end Mesh
end
end Explicit.Products
