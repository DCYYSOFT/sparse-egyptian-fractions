import Explicit.RetainPair
namespace Explicit.Distribution
open Finset Filter
open scoped Topology
noncomputable section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}

omit [NeZero q] in
theorem center_term (t : s.re = 2) {n : ℕ} (h : 0 < n) :
    ‖LSeries.term (fun n : ℕ => χ (n:ZMod q)) s n‖ ≤ (1/(n:ℝ))^2 := by
  rw [LSeries.term_of_ne_zero h.ne',norm_div,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),t,Real.rpow_two,div_pow,one_pow]
  exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)

theorem center_value (t : s.re = 2) : 1/4 ≤ ‖χ.LFunction s‖ := by
  let f := fun n : ℕ => χ (n:ZMod q)
  have a : 1 < s.re := by linarith
  have m : Summable (LSeries.term f s) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => χ.norm_le_one _) a
  have b (k : ℕ) : ‖∑ i ∈ range k, LSeries.term f s (3+i)‖ ≤ 1/2 := by
    have u := sum_le_sum (s := range k) (fun i _ => Local.successive
      (show 0 < (i:ℝ)+2 by positivity))
    have e := sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+2)) k
    simp only [Nat.cast_zero,zero_add,Nat.cast_add_one,show ∀ i : ℕ, (i:ℝ)+1+2=i+2+1 by intro;ring] at e
    rw [e] at u
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
      (u.trans (sub_le_self _ (by positivity))))
    intro i _
    have v := center_term χ t (by omega : 0 < 3+i)
    push_cast at v
    rwa [show (3:ℝ)+i=i+2+1 by ring] at v
  rw [χ.LFunction_eq_LSeries a]
  apply ge_of_tendsto (m.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)).norm
  filter_upwards with k
  change 1/4 ≤ ‖∑ i ∈ range (k+3), LSeries.term f s i‖
  rw [Nat.add_comm k 3,sum_range_add]
  have eq : (∑ i ∈ range 3, LSeries.term f s i) = 1 + LSeries.term f s 2 := by
    rw [sum_range_succ,sum_range_succ,sum_range_one,LSeries.term_zero,zero_add]
    simp [LSeries.term_of_ne_zero,f]
  rw [eq]
  have g : ‖LSeries.term f s 2‖ ≤ 1/4 := by
    exact (center_term χ t (by decide : 0 < 2)).trans (by norm_num)
  have w (x y : ℂ) : ‖x‖-‖y‖ ≤ ‖x+y‖ := by simpa using norm_sub_norm_le x (-y)
  have l := w (1:ℂ) (LSeries.term f s 2)
  have y := w (1+LSeries.term f s 2) (∑ i ∈ range k, LSeries.term f s (3+i))
  rw [norm_one] at l
  linarith [b k]
end
end Explicit.Distribution
