import Explicit.RampCoeff
namespace Explicit.Design
open Geometry LargeGaps Mark Real Finset
open Explicit.Oscillation
noncomputable section
variable {k H p q M N : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (e : Order k H 2) (i j : Fin 2) (R S : Fin 2 → RampData)
def Fits := ∀ i, (R i).edge/(R i).stretch ≤ Explicit.Oscillation.reach
def fourAt (N n : ℕ) :=
  (∏ a, D.rampAt N (R a) (e (.inr a)) n) * (∏ a, D.rampAt N (S a) (e (.inr a)) n)

theorem paired_four (N n : ℕ) :
    D.pairedAt e (D.sheet l e R) (D.sheet l e S) N n =
      D.removed l e N n ^ 2 * D.fourAt e R S N n := by
  rw [pairedAt,D.sheet_split,D.sheet_split,fourAt]
  ring

def sheetWeights (h : Fits R) (g : Fits S) (N q : ℕ) : FourWeights N where
  u := longCoeff N D.forbidden ((R j).shape (1000*H))
  v := longCoeff N D.forbidden ((S j).shape (1000*H))
  s := longCoeff N D.forbidden (D.longShape (R i) N q)
  t := longCoeff N D.forbidden (D.longShape (S i) N q)
  un d _ := coeff_norm (D.shape_support _ (h j)) _ _ d
  vn d _ := coeff_norm (D.shape_support _ (g j)) _ _ d
  sn d _ := coeff_norm (D.long_support _ (h i) N q) _ _ d
  tn d _ := coeff_norm (D.long_support _ (g i) N q) _ _ d

theorem sheet_match (h : Fits R) (g : Fits S) (v : q = 1 ∨ q.Prime) (ne : j ≠ i)
    (y : 1 < N) (n : ℕ) (d : q ∣ D.F n (e (.inr i))) :
    (D.sheetWeights i j R S h g N q).matchesAt D e i j (D.fourAt e R S N) q n := by
  simp only [FourWeights.matchesAt,sheetWeights]
  rw [D.long_eval _ _ y v (h i) n d,D.long_eval _ _ y v (g i) n d,
    coeff_sum y (D.shape_support _ (h j)) (D.positive _ _),
    coeff_sum y (D.shape_support _ (g j)) (D.positive _ _)]
  simp only [fourAt,Fin.prod_univ_two,rampAt,reduced,Complex.ofReal_mul]
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | simp <;> ring
end
end Explicit.Design
