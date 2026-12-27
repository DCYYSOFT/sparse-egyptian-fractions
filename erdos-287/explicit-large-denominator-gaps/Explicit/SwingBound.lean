import Explicit.Swing
namespace Explicit.Lattice.Rays
open Mark
noncomputable section
variable {m r n j : ℕ} {s : ℝ}

theorem blend_abs {F : SeqR → ℝ} (p : Sampled F) (v : 0 < j) (q : Fine m)
    (a : Term m) {B : ℝ} (l : 0 ≤ B)
    (e : ∀ i, node m a.x i ∧ node m a.x (i-1) → |F (twin i)| ≤ B) :
    |F (a.basis j)| ≤ 101*B := by
  have t := blend_bound (A := 0) p v q a.radius a.le (B := B)
    (fun i u => by rw [sub_zero];exact e i u)
  rw [mul_zero,sub_zero] at t
  exact t.trans (mul_le_mul_of_nonneg_right
    (le_of_abs_le (bend_bounds v q.pos a.radius.low q.fine).left) l)

theorem swing_bound (v : 0 < j) (q : Fine m) (u : Radius s) (l : 0 < n) (t : n ≤ m)
    (b c d : Term m) (h : room m r s b.x c.x d.x) :
    |swing m r n ((plain m u).basis j) (b.basis j) (c.basis j) (d.basis j)| ≤
      2*10^10*(n/m) := by
  have g := multi_swing m r n
  have p := q.pos
  have e : 101*(101*(101*(101*(98*((n:ℝ)/m))))) ≤ 2*10^10*(n/m) := by
    linarith [show 0 ≤ (n:ℝ)/m by positivity]
  refine le_trans ?_ e
  refine blend_abs (g.2.1 _ _ _) v q b (by positivity) fun _ b' => ?_
  refine blend_abs (g.2.2.1 _ _ _) v q c (by positivity) fun _ c' => ?_
  refine blend_abs (g.2.2.2 _ _ _) v q d (by positivity) fun _ d' => ?_
  have y := swing_twins v q u l t h b' c' d'
  rw [sub_zero] at y
  exact y.trans (mul_le_mul_of_nonneg_right
    (le_of_abs_le (bend_bounds v q.pos u.low q.fine).left) (by positivity))

def moved (h : Radius s) (t : n ≤ m) : Term m := ⟨s,n,h,t⟩

theorem quad_shift (v : 0 < j) (q : Fine m) (u : Radius s) (l : 0 < n) (t : n ≤ m)
    (b c d : Term m) (h : room m r s b.x c.x d.x) :
    |m*quad r (soft j m s) (b.f j) (c.f j) (d.f j)-
      m*quad r (forward n (soft j m s)) (b.f j) (c.f j) (d.f j)| ≤ 2*10^10*(n/m) := by
  have e := swing_bound v q u l t b c d h
  have f : forward n ((plain m u).basis j) = (moved u t).basis j := by
    funext i
    simp [forward,plain,Term.basis,moved,blend]
  have a : (plain m u).f j = soft j m s := by funext i;simp [Term.f,plain,forward]
  rw [swing,f,scale_eq q,scale_eq q,a] at e
  exact e
end
end Explicit.Lattice.Rays
