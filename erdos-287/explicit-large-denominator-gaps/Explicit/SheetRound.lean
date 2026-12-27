import Explicit.TwinRound
namespace Explicit.Design
open Geometry Real Finset LargeGaps Mark Filter
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (R S : Fin 2 → RampData)
theorem radius_pos : 0 < radius R :=
  add_pos_of_pos_of_nonneg delta_pos (sum_nonneg fun i _ =>
    div_nonneg (R i).edge_pos.le (R i).pos.le)

def sheetSum (N : ℕ) :=
  ∑ n ∈ D.grid N, D.pairedAt e (D.sheet l e R) (D.sheet l e S) N n

theorem sheet_round (m : onset H ≤ M) (r : radius R + radius S ≤ 0.98) :
    10^100*|D.sheetSum l e R S (scale M) -
      D.width*scale M/D.modulus * D.pairMain l e R S false (scale M)| ≤ (D.energy m l).K := by
  have t := D.attached_limit l e m R S (by simp) false
  apply le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul t)).abs)
  filter_upwards [eventually_ge_atTop (D.ceiling (scale M))] with B h
  have f := D.twin_round e (D.sheet l e R) (D.sheet l e S) e.injective h
  have y := two_total (D.poolAt B) _ _ (D.sheet_bound l e R) (D.sheet_bound l e S)
    (D.sheet_narrow l e R) (D.sheet_narrow l e S)
    (by linarith [radius_pos S]) (by linarith [radius_pos R])
    (show 1 < scale M by have := (onset_room D.large m).1;omega)
  have z : Fintype.card (Fin (H-2) ⊕ Fin 2) = H := by have := D.large; simp;omega
  rw [z] at y
  exact (mul_le_mul_of_nonneg_left (f.trans (mul_le_mul_of_nonneg_left y (by norm_num)))
    (by positivity)).trans (Distribution.sharp_rounding D.large m (D.relative_all m l _ (by simp)) r)
end
end Explicit.Design
