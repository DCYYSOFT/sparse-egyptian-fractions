import Explicit.ScaledSum
namespace Explicit.Products
open Real Finset Distribution
noncomputable section
variable {N H M : ℕ} {l u : ℝ}

theorem slab_empty (a : 0 < l) (b : 0 < u) (t : ℝ) :
    slab N l u t = exp (log N*t)*totalBand [] l u (exp (log N*t)) := by
  classical
  unfold slab totalBand
  simp only [coeff,ArithmeticFunction.one_apply,sum_ite_eq',mem_band a b (exp_pos _),
    Nat.cast_one,mul_one,Set.indicator,Set.mem_Ioc]
  split <;> simp_all

theorem slab_count (z : (0:ℝ) < N) (v : 0 < log N) (a : 0 < l) (b : 0 < u)
    (ws : List Segment) (t : ℝ) :
    discrete N ws (slab N l u) t =
      exp (log N*t)*totalBand (ws.map (·.window N)) l u (exp (log N*t)) := by
  induction ws generalizing t with
  | nil => exact slab_empty a b t
  | cons w ws ih =>
    change w.disc N (discrete N ws (slab N l u)) t = _
    rw [List.map_cons,band_step w _ z a b (exp_pos _),Finset.mul_sum]
    unfold Segment.disc
    refine sum_congr rfl fun p i => ?_
    have j : (0:ℝ) < p := by exact_mod_cast ((w.mem z).mp i).1.pos
    rw [ih,coord,mul_add,exp_add,mul_div_cancel₀ _ v.ne',exp_log j]
    field_simp

theorem rectangle_error (h : 10000 ≤ H) (m : onset H ≤ M) (a : 0 < l) (b : 0 < u)
    (ws : List Segment) :
    |(∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊, coeff (ws.map (·.window (scale M))) n) -
      average ws (slab (scale M) l u) 0| ≤ (10^72)^ws.length*(3*u*exp (-Y (scale M)/3)) := by
  have e := slab_product h m a b ws 0
  rw [slab_count (scale_pos h m) (by linarith [Design.log_ten h m]) a b] at e
  simpa only [mul_zero,exp_zero,one_mul,totalBand,band,div_one] using e
end
end Explicit.Products
