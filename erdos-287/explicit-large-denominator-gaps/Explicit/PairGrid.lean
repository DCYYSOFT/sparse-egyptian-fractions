import Explicit.PairSnap
namespace Explicit.Design
open Real Geometry Products Finset Mark Distribution
noncomputable section
set_option maxRecDepth 8192
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k}

theorem pair_comparison (m : onset H ≤ M) (h : a ≠ b) (X Y A B : ℕ → ℝ)
    (e : ∀ n ∈ D.grid (scale M), |X n-Y n| ≤ (1/10^150)*(A n+B n))
    (u : D.pairAvg l m h A ≤ 10^80) (v : D.pairAvg l m h B ≤ 10^80) :
    |D.pairAvg l m h X - D.pairAvg l m h Y| ≤ 1/10^50 := by
  let W := D.pairWeights l (scale M) h
  have g : |W.raw X-W.raw Y| ≤ (1/10^150)*(W.raw A+W.raw B) := by
    unfold Weights.raw
    rw [← sum_sub_distrib,← sum_add_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n i => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (W.nn n i)]
    exact (mul_le_mul_of_nonneg_left (e n i) (W.nn n i)).trans_eq (by ring)
  have kp : 0 < (D.energy m l).K := (D.actual l m).S.kp
  rw [pairAvg,pairAvg,← sub_div,abs_div,abs_of_pos kp]
  refine (div_le_div_of_nonneg_right g kp.le).trans ?_
  rw [mul_div_assoc,add_div]
  exact (mul_le_mul_of_nonneg_left (add_le_add u v) (by positivity)).trans (by norm_num)

theorem pair_grid (m : onset H ≤ M) (h : a ≠ b) (w : ShortChoice) (o : Observable)
    (g : Mesh)
    (u : D.pairAvg l m h (D.majorSquare (scale M) a b w.left) ≤ 10^80)
    (v : D.pairAvg l m h (D.majorSquare (scale M) a b w.right) ≤ 10^80) :
    |D.pairAvg l m h (fun n => o.original D (scale M) a n * w.test D (scale M) b n) -
      D.pairAvg l m h (fun n => o.approxAt g D (scale M) a n * w.test D (scale M) b n)| ≤
      3/10^50 := by
  have r := D.pair_clean l m h w (o.original D (scale M) a)
    (fun n i => (o.original_size D m a i).trans (exp_le_exp.mpr (by norm_num)))
    (fun _ _ => o.original_zero D a)
  have t := D.pair_clean l m h w (o.approxAt g D (scale M) a)
    (fun n _ => o.approx_size g D m a n) (fun _ => o.approx_zero g D m a)
  rw [abs_sub_comm] at t
  have e := D.pair_comparison l m h
    (fun n => clean D a (o.original D (scale M) a) n*w.test D (scale M) b n)
    (fun n => clean D a (o.approxAt g D (scale M) a) n*w.test D (scale M) b n)
    _ _ (fun _ i => D.pair_snap m a b w o g i) u v
  exact (abs_sub_le _ _ _).trans ((add_le_add r
    ((abs_sub_le _ _ _).trans (add_le_add e t))).trans (by norm_num))
end
end Explicit.Design
