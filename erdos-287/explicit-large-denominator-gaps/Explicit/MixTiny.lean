import Explicit.MixPoint
namespace Explicit.Design
open Geometry Mark Finset Real
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (m : onset H ≤ M)
variable {a b : Label k} (h : a ≠ b)

theorem long_tiny (i : Fin 2) :
    D.pairAvg l m h (fun n => D.tinyCount (scale M) (D.twoOrder h (.inr i)) n *
      D.longSquare (scale M) a b n) ≤ 1/10^15 := by
  let N := scale M
  let e := D.twoOrder h
  let K := (D.energy m l).K
  let U := fun x y : Bool => D.fourAt e (mixLines x y) (mixLines x y) N
  let V := fun n => D.removed l e N n ^ 2 * D.tinyCount N (e (.inr i)) n
  have cap (x y : Bool) : (∑ n ∈ D.grid N, V n * U x y n)/K ≤ 1/10^38 := by
    have t := D.long_sum l e (mixLines x y) i m (mix_fits x y) (mix_units x y)
    rw [← sum_div,D.forced_sum_eq l _ (D.log_pos_scale m)] at t
    refine le_trans (le_of_eq ?_) t
    congr 1
    apply sum_congr rfl
    intro n _
    rw [D.paired_four]
    unfold V U N
    ring
  have kp : 0 < K := (D.actual l m).S.kp
  change (∑ n ∈ D.grid N, D.removed l e N n ^ 2 *
    (D.tinyCount N (e (.inr i)) n * D.longSquare N a b n))/K ≤ _
  trans (∑ n ∈ D.grid N, V n * ∑ x : Bool, ∑ y : Bool, U x y n)/K
  · apply div_le_div_of_nonneg_right _ kp.le
    apply sum_le_sum
    intro n _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.mix_long_le h N n)
      (by unfold V tinyCount; positivity : 0 ≤ V n)
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := D.grid N) (t := (univ : Finset Bool)),sum_div]
  have g := sum_le_sum (s := (univ : Finset Bool)) fun x _ =>
    sum_le_sum (s := (univ : Finset Bool)) fun y _ => cap x y
  simp only [sum_div] at g
  exact g.trans (by norm_num)
end
end Explicit.Design
