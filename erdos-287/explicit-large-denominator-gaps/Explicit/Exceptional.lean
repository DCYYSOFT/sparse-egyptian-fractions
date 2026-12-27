import Explicit.BoxCharacter
namespace Explicit.Distribution
open Real LargeGaps
noncomputable section
variable {B α R : ℝ}

def hitBox (B α : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
  ∃ β t, Candidate B α β t ∧ χ.LFunction (atHeight β t) = 0

def exception (B α R : ℝ) (x : PrimitiveChar) :=
  let _ : NeZero x.q := ⟨x.pos.ne'⟩
  x.χ ≠ 1 ∧ (x.q:ℝ) ≤ exp (4*R) ∧ hitBox B α x.χ

theorem Box.unique_exception (U : Box B α) (r : R ≤ B) (x y : PrimitiveChar)
    (a : exception B α R x) (b : exception B α R y) : x = y := by
  by_contra n
  let _ : NeZero x.q := ⟨x.pos.ne'⟩
  let _ : NeZero y.q := ⟨y.pos.ne'⟩
  let _ : NeZero (x.q*y.q) := ⟨(Nat.mul_pos x.pos y.pos).ne'⟩
  obtain ⟨i,j,β,t,g,v⟩ := a
  obtain ⟨k,l,γ,s,w,u⟩ := b
  have c : exp (4*R) ≤ exp (8*B) := exp_le_exp.mpr (by linarith [U.large])
  have z : ((x.q*y.q:ℕ):ℝ) ≤ exp (8*B) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul j l (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp];linarith
  have m := (U.real_small (l.trans c) k w u).1
  have e := cross_positive (by linarith [U.pos] : 1 < 1+α) x y m
  have d := U.signal_le z (x.cross_ne y n) (t := 0) (by rw [abs_zero];positivity)
  linarith only [d,U.pole,U.zero_axis (j.trans c) i g v,U.zero_axis (l.trans c) k w u,
    mul_nonneg U.pos.le e]

theorem Box.exclusion_size (U : Box B α) (r : R ≤ B) (x : PrimitiveChar)
    (a : exception B α R x) : x.χ^2 = 1 ∧ (x.q:ℝ) ≤ exp (4*R) ∧ p1 x.q ≤ α/100 := by
  let _ : NeZero x.q := ⟨x.pos.ne'⟩
  obtain ⟨i,j,β,t,g,v⟩ := a
  have c : exp (4*R) ≤ exp (8*B) := exp_le_exp.mpr (by linarith [U.large])
  obtain ⟨w,b⟩ := U.real_small (j.trans c) i g v
  refine ⟨w,j,?_⟩
  have m := U.near_one g b
  have e : atHeight β t ∈ Metric.closedBall (1:ℂ) (1/4) :=
    Metric.mem_closedBall.mpr (by rw [dist_eq_norm];linarith [U.tiny])
  have k := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => x.χ.differentiableAt_LFunction s (.inr i)) (l_deriv i)
    (convex_closedBall _ _) e (Metric.mem_closedBall_self (by norm_num))
  rw [v,sub_zero,norm_sub_rev] at k
  have p := (L_one_lower i w).trans ((Complex.re_le_norm _).trans
    (k.trans (mul_le_mul_of_nonneg_left m (by positivity))))
  have := x.pos
  rw [div_le_iff₀ (by positivity)] at p
  rw [p1,div_le_iff₀ (by positivity)]
  linarith only [p]
end
end Explicit.Distribution
