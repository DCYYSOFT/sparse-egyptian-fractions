import Explicit.Blend
namespace Explicit.Lattice.Rays
open Mark
noncomputable section
structure Term (m : ℕ) where
  s : ℝ
  k : ℕ
  radius : Radius s
  le : k ≤ m

variable {m j r : ℕ}
def Term.x (a : Term m) := a.s-a.k/m
def Term.f (a : Term m) (j : ℕ) := forward a.k (soft j m a.s)
def Term.coeff (a : Term m) (j : ℕ) := slope j m a.s 0
def Term.basis (a : Term m) (j : ℕ) := blend j m a.s a.k

theorem Term.x_size (a : Term m) (q : Fine m) : |a.x| ≤ 1 := by
  have u := (div_le_one (Nat.cast_pos (α := ℝ) |>.mpr q.pos)).mpr (Nat.cast_le.mpr a.le)
  have v : 0 ≤ (a.k:ℝ)/m := by positivity
  unfold x
  rw [abs_le]
  constructor <;> linarith [a.radius.pos,a.radius.high,eps_pos]

def sampledScale (j : ℕ) (a b c d : Term m) :=
  a.coeff j*(b.coeff j*(c.coeff j*d.coeff j))

theorem four_blend (v : 0 < j) (q : Fine m) (a b c d : Term m)
    (h : room m r a.x b.x c.x d.x) :
    |scaled m r (a.basis j) (b.basis j) (c.basis j) (d.basis j)-
      sampledScale j a b c d*model a.x b.x c.x d.x| ≤ sampledScale j a b c d*(72*eps) := by
  have t := multi_scaled m r
  simp only [sampledScale,mul_assoc,Term.coeff,Term.basis]
  refine blend_bound (t.1 _ _ _) v q a.radius a.le fun _ u => ?_
  refine blend_bound (t.2.1 _ _ _) v q b.radius b.le fun _ y => ?_
  refine blend_bound (t.2.2.1 _ _ _) v q c.radius c.le fun _ z => ?_
  exact blend_bound (t.2.2.2 _ _ _) v q d.radius d.le fun _ w => four_twins q h u y z w

theorem sampled_scale {F : SeqR → ℝ} (p : Sampled F) (a : Term m) (j : ℕ) :
    F (a.basis j) = m*F (a.f j) := by
  obtain ⟨S,c,h⟩ := p
  rw [h,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem scale_eq (q : Fine m) (a b c d : Term m) (j r : ℕ) :
    scaled m r (a.basis j) (b.basis j) (c.basis j) (d.basis j) =
      m*quad r (a.f j) (b.f j) (c.f j) (d.f j) := by
  have t := multi_quad r
  have p : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  rw [scaled,sampled_scale (t.1 _ _ _),sampled_scale (t.2.1 _ _ _),
    sampled_scale (t.2.2.1 _ _ _),sampled_scale (t.2.2.2 _ _ _)]
  field_simp
end
end Explicit.Lattice.Rays
