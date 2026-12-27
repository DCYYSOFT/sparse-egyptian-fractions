import Explicit.SwingBound
namespace Explicit.Lattice.Rays
open Mark Finset
noncomputable section
variable {m r n j : ℕ} {s : ℝ}

theorem sampled_diff {F : SeqR → ℝ} (h : Sampled F) (n : ℕ) (f : SeqR) :
    F (stepDiff n f) = F f-F (forward n f) := by
  obtain ⟨S,c,u⟩ := h
  simp only [u,stepDiff,forward,mul_sub,sum_sub_distrib]

theorem scale_sample (m r : ℕ) : Multi (fun x y z w => m*quad r x y z w) :=
  ⟨fun _ _ _ => ((multi_quad r).1 _ _ _).scale _,fun _ _ _ => ((multi_quad r).2.1 _ _ _).scale _,
    fun _ _ _ => ((multi_quad r).2.2.1 _ _ _).scale _,fun _ _ _ => ((multi_quad r).2.2.2 _ _ _).scale _⟩

theorem diff_abs {F : SeqR → ℝ} (h : Sampled F) (u : Radius s) (p : n ≤ m) {K : ℝ}
    (e : ∀ a : Term m, a.s = s → |F (a.f j)| ≤ K) :
    |F (stepDiff n (soft j m s))| ≤ 2*K := by
  have t : (plain m u).f j = soft j m s := by funext i;simp [Term.f,plain,forward]
  have a := e (plain m u) rfl
  rw [t] at a
  rw [sampled_diff h,two_mul]
  exact (abs_sub _ _).trans (add_le_add a (e (moved u p) rfl))

theorem four_diff (v : 0 < j) (q : Fine m) (u : Radius s) (l : 0 < n) (t : n ≤ m)
    (h : room m r s s s s) :
    let g := stepDiff n (soft j m s)
    |m*quad r g g g g| ≤ 2*10^11*(n/m) := by
  intro g
  have p := scale_sample m r
  have e : 2*(2*(2*(2*10^10*((n:ℝ)/m)))) ≤ 2*10^11*(n/m) := by
    linarith [show 0 ≤ (n:ℝ)/m by positivity]
  refine le_trans ?_ e
  refine diff_abs (p.2.1 g g g) u t fun b i => ?_
  refine diff_abs (p.2.2.1 g _ g) u t fun c k => ?_
  refine diff_abs (p.2.2.2 g _ _) u t fun d z => ?_
  have y : room m r s b.x c.x d.x := by
    have a (a : Term m) (e : a.s = s) : a.x ≤ s := by
      rw [Term.x,e];exact sub_le_self _ (by positivity)
    unfold room at *
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [a b i,a c k,a d z] :
      s+b.x+c.x+d.x+12*eps ≤ s+s+s+s+12*eps) (Nat.cast_nonneg _)) h
  dsimp only [g]
  rw [sampled_diff ((multi_quad r).1 _ _ _),mul_sub]
  exact quad_shift v q u l t b c d y
end
end Explicit.Lattice.Rays
