import Explicit.SegmentSwap
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {H M : ℕ} {f g : ℝ → ℝ} {K l u : ℝ}

theorem disc_difference (h : 10000 ≤ H) (m : onset H ≤ M) (ws : List Segment)
    (b : ∀ x, |f x - g x| ≤ K) (t : ℝ) :
    |discrete (scale M) ws f t - discrete (scale M) ws g t| ≤ (10^71)^ws.length*K := by
  induction ws generalizing t with
  | nil => simpa [discrete] using b t
  | cons a ws ih =>
    have r := a.disc_bound h m (f := fun x => discrete (scale M) ws f x -
      discrete (scale M) ws g x) ih t
    simp only [Segment.disc, sub_div, Finset.sum_sub_distrib] at r
    rw [List.length_cons,pow_succ',mul_assoc]
    exact r

theorem cont_difference (w : Segment) (a : Regular f) (b : Regular g)
    (e : ∀ x, |f x - g x| ≤ K) (t : ℝ) :
    |w.cont f t - w.cont g t| ≤ 10^71*K := by
  have r := w.cont_bound (f := fun x => f x - g x) e t
  unfold Segment.cont at *
  simp_rw [sub_div] at r
  rwa [integral_sub (w.integrable a t) (w.integrable b t)] at r

theorem slab_product (h : 10000 ≤ H) (m : onset H ≤ M) (p : 0 < l) (q : 0 < u)
    (ws : List Segment) (t : ℝ) :
    |discrete (scale M) ws (slab (scale M) l u) t - average ws (slab (scale M) l u) t| ≤
      (10^72)^ws.length*(3*u*exp (-Y (scale M)/3)) := by
  let f := slab (scale M) l u
  have r : Regular f := regular_slab _ _ _
  let K := 3*u*exp (-Y (scale M)/3)
  have z : 0 ≤ K := by unfold K; positivity
  induction ws generalizing t with
  | nil => simpa [discrete,average] using z
  | cons w ws ih =>
    let d := discrete (scale M) ws f
    change |w.disc (scale M) d t - w.cont (average ws f) t| ≤ _
    refine (abs_sub_le _ (w.cont d t) _).trans ?_
    have x := disc_difference h m ws (slab_error w h m p q) t
    rw [← swap_discrete,← swap_average w ws r] at x
    refine (add_le_add x (cont_difference w (regular_discrete _ ws r)
      (regular_average ws r) ih t)).trans ?_
    rw [List.length_cons,pow_succ' (10^72:ℝ) ws.length,mul_assoc (10^72:ℝ) ((10^72)^ws.length)]
    have a : ((10:ℝ)^71)^ws.length*K ≤ ((10:ℝ)^72)^ws.length*K :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by norm_num) _) z
    change (10^71)^ws.length*K + 10^71*((10^72)^ws.length*K) ≤ 10^72*((10^72)^ws.length*K)
    linarith [show 0 ≤ ((10:ℝ)^72)^ws.length*K by positivity]
end
end Explicit.Products
