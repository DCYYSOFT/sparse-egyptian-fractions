import Explicit.TwinMove
namespace Explicit.Lattice.Rays
open Mark Finset
noncomputable section
variable {m r n j : ℕ} {s : ℝ}

def swing (m r n : ℕ) : Test := fun x y z w =>
  scaled m r x y z w-scaled m r (forward n x) y z w

theorem multi_swing (m r n : ℕ) : Multi (swing m r n) := by
  have p := multi_scaled m r
  exact p.sub (g := fun x y z w => scaled m r (forward n x) y z w)
    ⟨fun _ _ _ => forward_sample (p.1 _ _ _) _,fun _ _ _ => p.2.1 _ _ _,
      fun _ _ _ => p.2.2.1 _ _ _,fun _ _ _ => p.2.2.2 _ _ _⟩

def plain (m : ℕ) (h : Radius s) : Term m := ⟨s,0,h,Nat.zero_le _⟩
theorem plain_x (m : ℕ) (h : Radius s) : (plain m h).x = s := by simp [Term.x,plain]

theorem swing_single (v : 0 < j) (q : Fine m) (u : Radius s) (l : 0 < n) (t : n ≤ m)
    {y z w : ℝ} (h : room m r s y z w) {B C D : ℤ}
    (b : node m y B) (c : node m z C) (d : node m w D) :
    |swing m r n ((plain m u).basis j) (knot B) (knot C) (knot D)| ≤
      slope j m s 0*(98*((n:ℝ)/m)) := by
  change |swing m r n (blend j m s 0) _ _ _| ≤ _
  rw [blend_eval ((multi_swing m r n).1 _ _ _) q u,
    ← bend_mass q.pos u.pos (u.high.trans (by norm_num)),sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases g : curvature j m s i = 0
  · simp [g]
  have f := bend_nonneg v q.pos u.pos i
  rw [abs_mul,abs_of_nonneg f]
  have a := near_pair q u (Nat.zero_le m) g
  simp only [Nat.cast_zero,zero_div,sub_zero] at a ⊢
  exact mul_le_mul_of_nonneg_left
    (twin_gap q h a b c d l (sub_le_self s (by positivity : 0 ≤ (n:ℝ)/m)) (near_pair q u t g)) f

theorem swing_twins (v : 0 < j) (q : Fine m) (u : Radius s) (l : 0 < n) (t : n ≤ m)
    {y z w : ℝ} (h : room m r s y z w) {B C D : ℤ}
    (b : node m y B ∧ node m y (B-1)) (c : node m z C ∧ node m z (C-1))
    (d : node m w D ∧ node m w (D-1)) :
    |swing m r n ((plain m u).basis j) (twin B) (twin C) (twin D)-0| ≤
      slope j m s 0*(98*((n:ℝ)/m)) := by
  have g := multi_swing m r n
  refine twin_avg (g.2.2.2 _ _ _) d fun _ d' => ?_
  refine twin_avg (g.2.2.1 _ _ _) c fun _ c' => ?_
  refine twin_avg (g.2.1 _ _ _) b fun _ b' => ?_
  rw [sub_zero]
  exact swing_single v q u l t h b' c' d'
end
end Explicit.Lattice.Rays
