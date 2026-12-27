import Explicit.MixAverage
import Explicit.MixTiny
namespace Explicit.Design
open Geometry Mark Finset Real
noncomputable section
variable {k H p M : ℕ} {up : Bool} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b)
set_option maxHeartbeats 600000
theorem mix_window (W : D.PairWindow up) :
    |W.total D (scale M) (fun n => D.removed l (D.twoOrder h) (scale M) n ^ 2 *
      D.longSquare (scale M) a b n)/(D.energy m l).K - yMain*yMain| ≤ 9/10^14 := by
  let N := scale M
  let e := D.twoOrder h
  let K := (D.energy m l).K
  let U := fun x y : MixIndex => D.fourAt e (mixLines x.1 y.1) (mixLines x.2 y.2) N
  let V := fun n => D.removed l e N n ^ 2 * (W.f ((n:ℝ)/N)).re
  have t (x y : MixIndex) :
      |(∑ n ∈ D.fullGrid N, V n * U x y n)/K-singleMix (1000*H) x * singleMix (1000*H) y| ≤
      1/10^40 := by
    have z := D.smooth_mean l e 0 (mixLines x.1 y.1) (mixLines x.2 y.2) W m
      (mix_fits _ _) (mix_fits _ _) (mix_units _ _)
    rw [Fin.prod_univ_two] at z
    have r : ∑ n ∈ D.fullGrid N, V n * U x y n =
        D.smoothSum l e 0 (mixLines x.1 y.1) (mixLines x.2 y.2) W N 1 := by
      apply sum_congr rfl
      intro n _
      rw [selectedLong,ite_eq_left (one_dvd _),D.paired_four]
      unfold V U
      ring
    rw [r]
    exact z
  have eq : W.total D N (fun n => D.removed l e N n ^ 2 * D.longSquare N a b n) =
      ∑ n ∈ D.fullGrid N, V n * (∑ x, massMix x * ∑ y, massMix y * U x y n) := by
    apply sum_congr rfl
    intro n _
    dsimp only
    rw [D.mix_long_eq h]
    exact mul_right_comm _ _ _
  rw [eq,mix_swap]
  exact mix_approx D.smooth_order _ t

theorem long_mean :
    |D.pairAvg l m h (D.longSquare (scale M) a b)-yMain*yMain| ≤ 9/10^14 := by
  let V := fun n => D.removed l (D.twoOrder h) (scale M) n ^ 2 * D.longSquare (scale M) a b n
  have nn : ∀ n, 0 ≤ V n := fun n => by unfold V longSquare; positivity
  have n : 0 < scale M := by have := (onset_room D.large m).1;omega
  have k : 0 < (D.energy m l).K := (D.actual l m).S.kp
  rw [abs_le]
  exact ⟨(abs_le.mp (D.mix_window l m h (D.pairWindow false))).1.trans
    (sub_le_sub (div_le_div_of_nonneg_right
      ((D.sandwich (D.pairWindow false) n V nn).2 rfl) k.le) le_rfl),
    (sub_le_sub (div_le_div_of_nonneg_right ((D.sandwich (D.pairWindow true) n V nn).1 rfl) k.le)
      le_rfl).trans (abs_le.mp (D.mix_window l m h (D.pairWindow true))).2⟩
end
end Explicit.Design
