import Explicit.FourBlend
namespace Explicit.Lattice.Rays
open Mark
noncomputable section
variable {m j r : ℕ}

def inverse4 (i j k l : ℝ) := 1/i*(1/j*(1/k*(1/l)))
def predicted (a b c d : Term m) :=
  inverse4 a.s b.s c.s d.s*model a.x b.x c.x d.x

theorem scale_close (v : 0 < j) (q : Fine m) (a b c d : Term m) :
    Close (11*10^7) (42*10^10*eps) (sampledScale j a b c d) (inverse4 a.s b.s c.s d.s) := by
  have u (t : Term m) : Close 101 (10^5*eps) (t.coeff j) (1/t.s) :=
    bend_bounds v q.pos t.radius.low q.fine
  exact ((u a).mul ((u b).mul ((u c).mul (u d)))).widen (by norm_num) (by linarith [eps_pos])

theorem model_size {x y z w : ℝ} (a : |x| ≤ 1) (b : |y| ≤ 1) (c : |z| ≤ 1) (d : |w| ≤ 1) :
    |model x y z w| ≤ 8 :=
  (density_lip (β := 1/96) (by norm_num) (by norm_num)
    (show Close 1 0 x x from ⟨a,a,by simp⟩) ⟨b,b,by simp⟩ ⟨c,c,by simp⟩ ⟨d,d,by simp⟩).left

theorem smooth_main (v : 0 < j) (q : Fine m) (a b c d : Term m) (h : room m r a.x b.x c.x d.x) :
    |m*quad r (a.f j) (b.f j) (c.f j) (d.f j)-predicted a b c d| ≤ 4/10^12 := by
  have t := four_blend v q a b c d h
  rw [scale_eq q] at t
  have u := scale_close v q a b c d
  have k := model_size (a.x_size q) (b.x_size q) (c.x_size q) (d.x_size q)
  refine (abs_sub_le _ (sampledScale j a b c d*model a.x b.x c.x d.x) _).trans
    ((add_le_add t le_rfl).trans ?_)
  rw [predicted,← sub_mul,abs_mul]
  have e := mul_le_mul u.gap k (abs_nonneg _) (by have := eps_pos;positivity)
  have i := mul_le_mul_of_nonneg_right (le_of_abs_le u.left) (by have := eps_pos;positivity : 0 ≤ 72*eps)
  exact (add_le_add i e).trans (by unfold eps;norm_num)
end
end Explicit.Lattice.Rays
