import Explicit.LocalDisc
namespace Explicit.Distribution.LocalDisc
open Metric
noncomputable section
variable {c a z : ℂ} {f : ℂ → ℂ} {M : ℝ}

theorem cost (D : LocalDisc f c M) (u : dist a c < 5/4) (v : f a = 0)
    (h : dist z c ≤ 11/10) (t : 1 < z.re) :
    -(logDeriv f z).re ≤ -(logDeriv (peel f c a) z).re - (1/(z-a)).re + 4 :=
  peel_log u v (by linarith) (D.diff.differentiableAt (closedBall_mem_nhds_of_mem
    (mem_ball.mpr (by linarith)))) (D.right z (mem_closedBall.mpr (by linarith)) t)

theorem upper_aux (h : dist z c ≤ 11/10) (t : 1 < z.re) (n : ℕ)
    (D : LocalDisc f c M) (b : M ≤ n/10) : -(logDeriv f z).re ≤ 500*M := by
  induction n generalizing f M with
  | zero =>
    norm_num at b
    exact (D.pos.not_ge b).elim
  | succ n ih =>
    by_cases p : ∃ a ∈ ball c (5/4), f a = 0
    · obtain ⟨a,u,v⟩ := p
      have g := mem_ball.mp u
      have k : a.re ≤ 1 := le_of_not_gt (fun w =>
        D.right a (mem_closedBall.mpr (by linarith)) w v)
      have w : 0 ≤ (1/(z-a)).re := by
        rw [one_div,Complex.inv_re,Complex.sub_re]
        exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
      have i := ih (D.step g v) (by push_cast at b;linarith)
      linarith [D.cost g v h t]
    · push Not at p
      have r : ball c (5/4) ⊆ closedBall c (3/2) := ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))
      have i := log_estimate D.pos (by norm_num : (11:ℝ)/10 < 6/5) (by norm_num : (6:ℝ)/5 < 5/4)
        h (D.diff.mono r) p (fun x m => (D.bound x (r m)).le)
      norm_num at i
      linarith [D.pos,(abs_le.mp (Complex.abs_re_le_norm (logDeriv f z))).1]

theorem upper (D : LocalDisc f c M) (h : dist z c ≤ 11/10) (t : 1 < z.re) :
    -(logDeriv f z).re ≤ 500*M :=
  upper_aux h t ⌈10*M⌉₊ D (by linarith [Nat.le_ceil (10*M)])

theorem retain (D : LocalDisc f c M) (u : dist a c < 5/4) (v : f a = 0)
    (h : dist z c ≤ 11/10) (t : 1 < z.re) :
    -(logDeriv f z).re + (1/(z-a)).re ≤ 500*M := by
  linarith [D.cost u v h t,(D.step u v).upper h t]
end
end Explicit.Distribution.LocalDisc
