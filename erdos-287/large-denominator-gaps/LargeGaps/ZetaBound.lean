import Mathlib.NumberTheory.LSeries.Dirichlet
namespace LargeGaps
open ArithmeticFunction
open scoped ComplexOrder ArithmeticFunction.Moebius

theorem series_bound {x : ℝ} (hx : 1 < x) {s : ℂ} (hs : x ≤ s.re)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) : ‖LSeries f s‖ ≤ ‖riemannZeta x‖ := by
  have xp : 1 < (x:ℂ).re := hx
  have e (n : ℕ) : ‖LSeries.term f s n‖ ≤ ‖LSeries.term 1 x n‖ := by
    apply le_trans _ (LSeries.norm_term_le_of_re_le_re 1 (s := x) (s' := s) hs n)
    exact LSeries.norm_term_le s (by simpa using hf n)
  have sm : Summable (LSeries.term 1 x) := LSeriesSummable_one_iff.mpr xp
  have tr := Summable.of_nonneg_of_le (fun i => norm_nonneg _) e sm.norm
  have eq : ((∑' n, ‖LSeries.term 1 x n‖ : ℝ) : ℂ) = riemannZeta x := by
    rw [Complex.ofReal_tsum,← LSeries_one_eq_riemannZeta xp]
    apply tsum_congr
    intro n
    exact (Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg (by simp) x)).symm
  rw [← eq,Complex.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
  exact (norm_tsum_le_tsum_norm tr).trans (tr.tsum_le_tsum e sm.norm)

theorem zeta_bound {x : ℝ} (hx : 1 < x) {s : ℂ} (hs : x ≤ s.re) :
    ‖riemannZeta s‖ ≤ ‖riemannZeta x‖ ∧ ‖(riemannZeta s)⁻¹‖ ≤ ‖riemannZeta x‖ := by
  rw [← LSeries_one_eq_riemannZeta (hx.trans_le hs)]
  constructor
  · exact series_bound hx hs 1 (by simp)
  · rw [inv_eq_of_mul_eq_one_right (LSeries_one_mul_Lseries_moebius (hx.trans_le hs))]
    apply series_bound hx hs
    intro n
    rw [Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n := n))
end LargeGaps
