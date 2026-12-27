import Explicit.KnotOrder
namespace Explicit.Lattice.Rays
noncomputable section

structure Close (M e x y : ℝ) : Prop where
  left : |x| ≤ M
  right : |y| ≤ M
  gap : |x-y| ≤ e

namespace Close
variable {M N e f x y z w : ℝ}
theorem widen (h : Close M e x y) (m : M ≤ N) (p : e ≤ f) : Close N f x y :=
  ⟨h.left.trans m,h.right.trans m,h.gap.trans p⟩

theorem upper (h : Close M e x y) (k : Close M e z w) : Close M e (max x z) (max y w) := by
  obtain ⟨a,b⟩ := abs_le.mp h.gap
  obtain ⟨c,d⟩ := abs_le.mp k.gap
  refine ⟨?_,?_,?_⟩
  · simp only [max_def];split;exact k.left;exact h.left
  · simp only [max_def];split;exact k.right;exact h.right
  · simp only [max_def,abs_le];split_ifs <;> constructor <;> linarith

theorem lower (h : Close M e x y) (k : Close M e z w) : Close M e (min x z) (min y w) := by
  obtain ⟨a,b⟩ := abs_le.mp h.gap
  obtain ⟨c,d⟩ := abs_le.mp k.gap
  refine ⟨?_,?_,?_⟩
  · simp only [min_def];split;exact h.left;exact k.left
  · simp only [min_def];split;exact h.right;exact k.right
  · simp only [min_def,abs_le];split_ifs <;> constructor <;> linarith

theorem clamp (h : Close M e x y) : Close M e (max x 0) (max y 0) := by
  have t := (abs_nonneg _).trans h.left
  have u := (abs_nonneg _).trans h.gap
  exact h.upper ⟨by simpa using t,by simpa using t,by simpa using u⟩

theorem add (h : Close M e x y) (k : Close N f z w) : Close (M+N) (e+f) (x+z) (y+w) :=
  ⟨(abs_add_le _ _).trans (add_le_add h.left k.left),
    (abs_add_le _ _).trans (add_le_add h.right k.right),
    by rw [add_sub_add_comm];exact (abs_add_le _ _).trans (add_le_add h.gap k.gap)⟩

theorem sub (h : Close M e x y) (k : Close N f z w) : Close (M+N) (e+f) (x-z) (y-w) :=
  ⟨(abs_sub _ _).trans (add_le_add h.left k.left),
    (abs_sub _ _).trans (add_le_add h.right k.right),
    by rw [sub_sub_sub_comm];exact (abs_sub _ _).trans (add_le_add h.gap k.gap)⟩

theorem mul (h : Close M e x y) (k : Close N f z w) : Close (M*N) (M*f+e*N) (x*z) (y*w) := by
  have t := (abs_nonneg _).trans h.left
  have u := (abs_nonneg _).trans h.gap
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul];exact mul_le_mul h.left k.left (abs_nonneg _) t
  · rw [abs_mul];exact mul_le_mul h.right k.right (abs_nonneg _) t
  · rw [show x*z-y*w = x*(z-w)+(x-y)*w by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul h.left k.gap (abs_nonneg _) t)
      (mul_le_mul h.gap k.right (abs_nonneg _) u)
end Close
end
end Explicit.Lattice.Rays
