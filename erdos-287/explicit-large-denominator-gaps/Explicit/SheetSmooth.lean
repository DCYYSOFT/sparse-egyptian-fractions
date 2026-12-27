import Explicit.SheetPath
namespace Explicit.Design
open Geometry LargeGaps Mark Real Finset
open Explicit.Oscillation
noncomputable section
variable {k H p q M N : ℕ} {up : Bool} (D : Design k H p) (l : 1940400 ≤ log H)
variable (e : Order k H 2) (i : Fin 2) (R S : Fin 2 → RampData) (W : D.PairWindow up)
def smoothSum (N q : ℕ) :=
  W.total D N (D.selectedLong e i q (D.pairedAt e (D.sheet l e R) (D.sheet l e S) N))

def windowRatio := (∫ x : ℝ, W.f x).re / D.width
theorem ratio_close : |D.windowRatio W-1| ≤ 2/10^50 := by
  have t := (exp_pos _).trans D.endpoints.1
  rw [windowRatio,div_sub_one t.ne',abs_div,abs_of_pos t,div_le_iff₀ t]
  exact W.area.trans_eq (by rw [margin];ring)

theorem ratio_bounds : 0 ≤ D.windowRatio W ∧ D.windowRatio W ≤ 2 := by
  have t := abs_le.mp (D.ratio_close W)
  constructor <;> linarith

theorem smooth_error (m : onset H ≤ M) (h : Fits R) (g : Fits S)
    (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (b : (q:ℝ) ≤ exp (log (scale M)/10^70)) {V : ℝ}
    (eq : D.cycleSum l e R S i (scale M) q = (D.longPeriod q (scale M):ℝ)/D.modulus/q * V) :
    let X := D.width*scale M/D.modulus
    |D.smoothSum l e i R S W (scale M) q - D.windowRatio W*(X/q*V)| ≤
      (D.energy m l).K*((1/(q:ℝ))^2/10^100) := by
  intro X
  obtain ⟨j,ne⟩ := exists_ne i
  have y : 1 < scale M := by have := (onset_room D.large m).1;omega
  have a := D.path_error l e i j m v u b ne (D.sheetWeights i j R S h g _ q) W
    (D.fourAt e R S (scale M)) (D.sheet_match e i j R S h g v ne y)
  dsimp only at a
  have z : (fun n => D.removed l e (scale M) n ^ 2 * D.fourAt e R S (scale M) n) =
      D.pairedAt e (D.sheet l e R) (D.sheet l e S) (scale M) := funext fun n =>
    (D.paired_four l e R S _ _).symm
  rw [z] at a
  let T := D.longPeriod q (scale M)
  change |D.smoothSum l e i R S W (scale M) q - D.cycleSum l e R S i (scale M) q *
    (scale M/(T:ℝ) * (∫ x : ℝ, W.f x).re)| ≤ _ at a
  have tp : (T:ℝ) ≠ 0 := by exact_mod_cast (D.long_period_pos q (scale M)).ne'
  have wp := ((exp_pos _).trans D.endpoints.1).ne'
  have e₁ : (T:ℝ)/D.modulus/q * V * (scale M/(T:ℝ) * (∫ x : ℝ, W.f x).re) =
      D.windowRatio W*(X/q*V) := by
    unfold windowRatio X
    field_simp
  rw [eq,e₁] at a
  apply a.trans
  have qp : (0:ℝ) < q := by exact_mod_cast (v.elim (fun r => r.symm ▸ Nat.one_pos) Nat.Prime.pos)
  rw [div_pow,one_pow,div_div,← mul_div_assoc]
  rw [mul_one,le_div_iff₀ (by positivity)]
  linarith only [D.osc_relative l m b]
end
end Explicit.Design
