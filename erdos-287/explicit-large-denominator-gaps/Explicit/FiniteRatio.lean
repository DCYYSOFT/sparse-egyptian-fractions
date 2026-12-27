import Explicit.LogSeries
namespace Explicit.Local
open LargeGaps Finset Real
noncomputable section
variable {ι : Type*} {H : ℕ} {t w : ℝ}

theorem finite_ratio (s : Finset ι) (x y : ι → ℂ) (b : 10000 ≤ H)
    (m : s.card ≤ H) (a : 0 ≤ t) (v : 0 ≤ w) (l : 1920*(H:ℝ)^2*w ≤ 1/2)
    (hx : ∀ i ∈ s, 0 ≤ (x i).re) (hy : ∀ i ∈ s, 0 ≤ (y i).re)
    (z : ∀ i ∈ s, t*‖x i‖ ≤ w) (S : Finset (Above (H^2))) :
    ‖(∏ p ∈ S, ratioAt s (phases x t p) (phases y t p) H (1/p.val))-1‖ ≤
      3840*(H:ℝ)^2*w := by
  let f := fun p : Above (H^2) => ratioAt s (phases x t p) (phases y t p) H (1/p.val) - 1
  have g : ∑ p ∈ S, ‖f p‖ ≤ 1920*(H:ℝ)^2*w := by
    have u : ∑ n ∈ S.image Subtype.val, logTerm n ≤ 3 :=
      (log_series.1.sum_le_tsum _ (fun _ _ =>
        div_nonneg (log_natCast_nonneg _) (sq_nonneg _))).trans log_series.2
    rw [sum_image Subtype.val_injective.injOn] at u
    have c := mul_le_mul_of_nonneg_left u (show 0 ≤ 640*(H:ℝ)^2*w by positivity)
    rw [mul_sum] at c
    refine (sum_le_sum (s := S) fun p _ => prime_ratio s x y p b m a v hx hy z).trans ?_
    exact c.trans (by ring_nf;exact le_rfl)
  have e := (product_linear S f (g.trans l)).1.trans (mul_le_mul_of_nonneg_left g (by norm_num))
  simp only [f,add_sub_cancel] at e
  exact e.trans (by ring_nf;exact le_rfl)
end
end Explicit.Local
