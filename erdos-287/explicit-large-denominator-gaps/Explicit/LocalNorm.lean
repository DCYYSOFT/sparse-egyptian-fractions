import Explicit.PeelNorm
namespace Explicit.Distribution.LocalDisc
open Metric
noncomputable section
variable {c z : ℂ} {f : ℂ → ℂ} {M r : ℝ}

theorem norm_aux (h : dist z c ≤ 11/10) (hr : 0 < r) (t : r ≤ 1) (n : ℕ)
    (D : LocalDisc f c M) (b : M ≤ n/10)
    (u : ∀ x ∈ ball c (5/4), f x = 0 → r ≤ dist z x) :
    r*‖logDeriv f z‖ ≤ 500*M := by
  induction n generalizing f M with
  | zero =>
    norm_num at b
    exact (D.pos.not_ge b).elim
  | succ n ih =>
    by_cases p : ∃ a ∈ ball c (5/4), f a = 0
    · obtain ⟨a,m,v⟩ := p
      have g := mem_ball.mp m
      have i := ih (D.step g v) (by push_cast at b;linarith) (by
        intro x j e
        apply u x j
        by_contra w
        have ne : x ≠ a := by rintro rfl;contradiction
        rw [peel_formula v ne] at e
        exact (div_ne_zero (mul_ne_zero (mirror_ne g (by linarith [mem_ball.mp j] : dist x c ≤ 3/2))
          (div_ne_zero w (sub_ne_zero.mpr ne))) (by norm_num)) e)
      have w : f z ≠ 0 := fun e => by
        have := u z (mem_ball.mpr (by linarith)) e
        simp [hr.not_ge] at this
      have j := peel_norm g v (by linarith : dist z c ≤ 3/2)
        (D.diff.differentiableAt (closedBall_mem_nhds_of_mem (mem_ball.mpr (by linarith)))) w
      have a1 : r*(1/dist z a) ≤ 1 := by
        rw [← mul_div_assoc,mul_one,div_le_iff₀ (hr.trans_le (u a m v)),one_mul]
        exact u a m v
      linarith only [i,t,mul_le_mul_of_nonneg_left j hr.le,a1]
    · push Not at p
      have y : ball c (5/4) ⊆ closedBall c (3/2) := ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))
      have i := log_estimate D.pos (by norm_num : (11:ℝ)/10 < 6/5) (by norm_num : (6:ℝ)/5 < 5/4)
        h (D.diff.mono y) p (fun x m => (D.bound x (y m)).le)
      norm_num at i
      exact (mul_le_of_le_one_left (norm_nonneg _) t).trans (by linarith [D.pos])

theorem norm_log (D : LocalDisc f c M) (h : dist z c ≤ 11/10) (hr : 0 < r) (t : r ≤ 1)
    (u : ∀ x ∈ ball c (5/4), f x = 0 → r ≤ dist z x) :
    ‖logDeriv f z‖ ≤ 500*M/r := by
  rw [le_div_iff₀ hr,mul_comm]
  exact norm_aux h hr t ⌈10*M⌉₊ D (by linarith [Nat.le_ceil (10*M)]) u
end
end Explicit.Distribution.LocalDisc
