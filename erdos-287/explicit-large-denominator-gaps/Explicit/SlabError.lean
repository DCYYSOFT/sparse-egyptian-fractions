import Explicit.SlabCut
namespace Explicit.Products
open Real Distribution MeasureTheory
noncomputable section
variable {H M : ℕ} {l u : ℝ} (w : Segment)

theorem slab_error (h : 10000 ≤ H) (m : onset H ≤ M) (p : 0 < l) (q : 0 < u) (t : ℝ) :
    |w.disc (scale M) (slab (scale M) l u) t - w.cont (slab (scale M) l u) t| ≤
      3*u*exp (-Y (scale M)/3) := by
  let N := scale M
  have y := scale_pos h m
  have v : 0 < log N := by unfold N; linarith [Design.log_ten h m]
  let a := max w.a (log l/log N-t)
  let b := min w.b (log u/log N-t)
  rw [disc_cut w v p q,cont_cut w v p q,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  by_cases e : a ≤ b
  · rw [← intervalIntegral.integral_of_le e]
    refine (mul_le_mul_of_nonneg_left (scale_count h m (w.low.trans (le_max_left _ _)) e
      ((min_le_left _ _).trans w.high)) (exp_pos _).le).trans ?_
    have r : exp (log N*t)*(N:ℝ)^b ≤ u := by
      rw [rpow_def_of_pos y,← exp_add,← log_le_log_iff (exp_pos _) q,log_exp]
      have j : b ≤ log u/log N-t := min_le_right _ _
      rw [le_sub_iff_add_le,le_div_iff₀ v] at j
      linarith
    calc
      _ = 3*(exp (log N*t)*(N:ℝ)^b)*exp (-Y N/3) := by unfold b N; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (exp_pos _).le
  · have j := le_of_not_ge e
    have r := Nat.floor_mono (rpow_le_rpow_of_exponent_le ((log_nonneg_iff y).mp v.le) j)
    rw [Set.Ioc_eq_empty (not_lt.mpr j),primeCount,Finset.Ioc_eq_empty_of_le r]
    simp
    positivity
end
end Explicit.Products
