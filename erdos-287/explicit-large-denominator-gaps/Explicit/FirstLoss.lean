import Explicit.MarkCount
namespace Explicit.Lattice
open Real Mark Finset
noncomputable section
variable {j m : ℕ}
set_option maxRecDepth 8192

def raw (i : Entry) (j m : ℕ) : Stat := fun d y =>
  Mark.multiplicity i univ (coords m y) *
    (delta (profile j m (s i)) d y * delta (profile j m (z i)) d y)

theorem raw_eq (i : Entry) (j m d : ℕ) (y : Fin d → ℕ) :
    raw i j m d y = testAt j i univ (coords m y) := by
  unfold raw profile; rw [delta_alt,delta_alt,testAt,mul_assoc]

theorem prod_loss {a b x y : ℝ} (u : |a| ≤ 5) (v : 1 ≤ b) :
    |a*(x*y)| ≤ 5*(b*(x*x)+b*(y*y)) := by
  rw [abs_mul,← mul_add]
  apply mul_le_mul u _ (abs_nonneg _) (by linarith)
  refine le_trans ?_ (le_mul_of_one_le_left (by nlinarith) v)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]

theorem first_loss (p : 0 < j) (q : 0 < m) (i : Entry) :
    |m*expect m (fun _ => free (.one i) j m)-m*expect m (raw i j m)| ≤ 1/10^60 := by
  have u : (0:ℝ) < m := by positivity
  have a : (m:ℝ)/10^70 < m := by linarith
  let v := profile j m (s i)
  let w := profile j m (z i)
  have e : |expect m (fun _ => free (.one i) j m)-expect m (raw i j m)| ≤
      expect m (fun d y => 5*(lost m v d y+lost m w d y)) := by
    apply expect_compare
    intro d y _ h
    unfold free
    split
    · rw [Observable.eval,raw_eq,sub_self,abs_zero]
      have t := tiny_pos m y
      unfold lost
      exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg t (mul_self_nonneg _))
        (mul_nonneg t (mul_self_nonneg _)))
    · rw [zero_sub,abs_neg]
      exact prod_loss (mark_count q h i) (tiny_bad (by assumption))
  rw [expect_mul,expect_add] at e
  rw [← mul_sub,abs_mul,abs_of_pos u]
  apply (mul_le_mul_of_nonneg_left e u.le).trans
  have b : m*expect m (lost m v) ≤ 101^2/10^70 := loss_bound p q (ramp_support i).2 a
  have c : m*expect m (lost m w) ≤ 101^2/10^70 := loss_bound p q (ramp_support i).1 a
  linarith only [b,c]
end
end Explicit.Lattice
