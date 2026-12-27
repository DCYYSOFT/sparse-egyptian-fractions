import Explicit.LocalUpper
namespace Explicit.Distribution.LocalDisc
open Metric
variable {c a b z : ℂ} {f : ℂ → ℂ} {M : ℝ}

theorem retain_pair (D : LocalDisc f c M)
    (u : dist a c < 5/4) (v : f a = 0) (i : dist b c < 5/4) (j : f b = 0) (ne : b ≠ a)
    (h : dist z c ≤ 11/10) (t : 1 < z.re) :
    -(logDeriv f z).re + (1/(z-a)).re + (1/(z-b)).re ≤ 500*M := by
  have e : peel f c a b = 0 := by rw [peel_formula v ne,j];simp
  linarith [D.cost u v h t,(D.step u v).retain i e h t]
end Explicit.Distribution.LocalDisc
