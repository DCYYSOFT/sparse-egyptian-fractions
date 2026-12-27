import Explicit.ForbiddenProduct
namespace Explicit.Design
open LargeGaps Finset
noncomputable section
variable {k H p : ℕ} (D : Design k H p) {x y : ℂ} {t : ℝ}
def unitFactor (x y : ℂ) (t : ℝ) (q : ℕ) := localZ (1/q) (pWave q x t) (pWave q y t)
def basic (x y : ℂ) (t : ℝ) := ∏ q ∈ D.forbidden.primeFactors, unitFactor x y t q

theorem basic_adjust (a : 0 ≤ t) (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    D.basic x y t = (D.boost:ℂ)⁻¹ * D.adjustment x y t := by
  rw [basic,boost,adjustment,Complex.ofReal_prod,← prod_inv_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro q h
  have m := Nat.prime_of_mem_primeFactors h
  rw [unitFactor,Local.shift_eq (by positivity) (above_half (w := 0) ⟨q,m,m.pos⟩)
    (pWave_bound m.pos hx a) (pWave_bound m.pos hy a)]
  simp

theorem basic_split (x y : ℂ) (t : ℝ) :
    D.basic x y t = (∏ q ∈ below (H^2), basicFactor x y t q) *
      ∏ q ∈ D.omitted, unitFactor x y t q.val :=
  D.split_forbidden (unitFactor x y t)
end
end Explicit.Design
