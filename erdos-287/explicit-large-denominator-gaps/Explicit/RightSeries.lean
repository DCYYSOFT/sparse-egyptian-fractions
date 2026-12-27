import Explicit.SharpCost
namespace Explicit.Perron
open Real Distribution ArithmeticFunction
noncomputable section
variable {c : ℝ} {s : ℂ} {a : ℕ → ℂ}

def major (c : ℝ) (n : ℕ) := if n = 0 then 0 else (vonMangoldt n + 1)/(n:ℝ)^c

theorem major_sum (h : 1 < c) :
    HasSum (major c) (poleSignal c 0 + (riemannZeta c).re) := by
  have t : 1 < (c:ℂ).re := h
  have p : Summable (LSeries.term 1 c) := LSeriesSummable_one_iff.mpr t
  have w := Complex.hasSum_re p.hasSum
  change HasSum _ (LSeries 1 c).re at w
  rw [LSeries_one_eq_riemannZeta t] at w
  convert (pole_sum h 0).add w using 1
  funext n
  by_cases e : n = 0
  · simp [e,scaleTerm,major]
  simp only [scaleTerm,major,ite_eq_right e,show twist 0 n = 1 by simp [twist],Complex.one_re,
    mul_one,LSeries.term_of_ne_zero e,Pi.one_apply,add_div]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_cpow (by positivity),one_div,one_div,
    ← Complex.ofReal_inv,Complex.ofReal_re]

structure Small (a : ℕ → ℂ) : Prop where
  zero : a 0 = 0
  bound : ∀ n, ‖a n‖ ≤ vonMangoldt n + 1

namespace Small
variable (g : Small a)
include g
theorem bound_log (n : ℕ) : ‖a n‖ ≤ Real.log n + 1 :=
  (g.bound n).trans (by linarith [vonMangoldt_le_log (n := n)])

theorem bound_atom (s : ℂ) (n : ℕ) : ‖atom a s n‖ ≤ major s.re n := by
  by_cases e : n = 0
  · simp [e,atom,g.zero,major]
  rw [atom_term g.zero,LSeries.term_of_ne_zero e,norm_div,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),major,ite_eq_right e]
  exact div_le_div_of_nonneg_right (g.bound n) (by positivity)

theorem summable (h : 1 < s.re) : Summable (atom a s) :=
  Summable.of_norm ((major_sum h).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (g.bound_atom s))

theorem right_bound (h : 1 < s.re) :
    ‖∑' n, atom a s n‖ ≤ poleSignal s.re 0 + (riemannZeta s.re).re :=
  (g.summable h).hasSum.norm_le_of_bounded (major_sum h) (g.bound_atom s)
end Small
end
end Explicit.Perron
