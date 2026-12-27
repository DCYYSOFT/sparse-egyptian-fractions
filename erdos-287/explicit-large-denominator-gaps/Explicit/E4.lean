import Explicit.RectBudget
namespace Explicit.Products
open Real Distribution Finset
noncomputable section
variable {H M : ℕ} {l u : ℝ}

theorem e4 (h : 10000 ≤ H) (m : onset H ≤ M) (s : Span H (scale M) l u)
    (r : u ≤ 10^9*(u-l)) (ws : List Segment) (w v : Segment) (e : ws.length+2 ≤ H) :
    |log (scale M)/(u-l)*(∑ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊,
      coeff ((ws ++ [w,v]).map (·.window (scale M))) n) - sectionValue ws w v| ≤
        1/√(log (scale M)) := by
  let N := scale M
  let L := log N
  have p := scale_pos h m
  have a := (mul_pos p (exp_pos _)).trans_le s.lo
  have b := a.trans_le s.ord
  have c : l < u := by linarith
  have t : 0 < L := by unfold L N; linarith [Design.log_ten h m]
  let δ := (H:ℝ)^6/L
  have d : 0 ≤ δ := by unfold δ; positivity
  have i : 1-δ ≤ log l/L := by
    have j := log_le_log (mul_pos p (exp_pos _)) s.lo
    rw [log_mul p.ne' (exp_pos _).ne',log_exp] at j
    unfold δ
    rw [le_div_iff₀ t,sub_mul,div_mul_cancel₀ _ t.ne']
    unfold L N
    linarith
  have j : log u/L ≤ 1+δ := by
    have k := log_le_log b s.hi
    rw [log_mul p.ne' (exp_pos _).ne',log_exp] at k
    unfold δ
    rw [div_le_iff₀ t,add_mul,div_mul_cancel₀ _ t.ne']
    unfold L N
    linarith
  refine (abs_sub_le _ (L/(u-l)*average (ws ++ [w,v]) (slab N l u) 0) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos (div_pos t (sub_pos.mpr c))]
  refine (add_le_add (mul_le_mul_of_nonneg_left (rectangle_error h m a b _)
    (div_pos t (sub_pos.mpr c)).le) (section_error t a c d i j ws w v)).trans ?_
  rw [List.length_append,show [w,v].length = 2 from rfl]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (show 0 ≤ 10^211*δ by positivity))) (rect_combine h m e c r)
  exact (pow_le_pow_left₀ (by positivity) (by norm_num : (10:ℝ)^71 ≤ 10^72) _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
end
end Explicit.Products
