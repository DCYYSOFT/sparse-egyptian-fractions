import Explicit.LayerVolume
namespace Explicit.Mark.Observable
open Real Finset Geometry Products Distribution
noncomputable section
variable {k H p M : ℕ} (o : Observable) (g : Mesh) (D : Design k H p) (l : 1940400 ≤ log H)

theorem composite_mean (m : onset H ≤ M) (c : Clear (scale M) p) (a : Label k) :
    let N := scale M
    |(D.weights l N).raw (fun n => boxTotal g (1000*H) o.eval N (D.F n a))/(D.energy m l).J -
      D.common l m a * o.totalVolume g (1000*H)| ≤ 1/10^50 := by
  intro N
  have e : (D.weights l N).raw (fun n => boxTotal g (1000*H) o.eval N (D.F n a)) =
      ∑ d ∈ Icc 2 (2*10^70), (D.weights l N).raw
        (fun n => boxLayer g (1000*H) o.eval N d (D.F n a)) := by
    simp only [Weights.raw,boxTotal,mul_sum]
    rw [sum_comm]
  rw [e,sum_div,totalVolume]
  refine (sum_scale_error _ _ _ _ (fun d i => o.layer_error g D l m c a
    (mem_Icc.mp i).1 (mem_Icc.mp i).2)).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right g.mesh_count (by positivity)).trans (mesh_room D.large l m)

theorem prime_eval : |o.eval primeValue| ≤ 1 := by
  have h (i : Entry) : |primeValue i| ≤ 1 := by unfold primeValue;split <;> norm_num
  cases o with
  | one i => exact h i
  | two i j =>
    rw [eval,abs_mul]
    exact (mul_le_mul (h i) (h j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem approx_mean (m : onset H ≤ M) (c : Clear (scale M) p) (a : Label k) :
    let N := scale M
    |(D.weights l N).raw (o.approxAt g D N a)/(D.energy m l).J -
      (o.eval primeValue + D.common l m a * o.totalVolume g (1000*H))| ≤ 2/10^15 := by
  intro N
  let W := D.weights l N
  let J := (D.energy m l).J
  have e : W.raw (o.approxAt g D N a) = o.eval primeValue * W.raw (indicator D a) +
      W.raw (fun n => boxTotal g (1000*H) o.eval N (D.F n a)) := by
    simp only [Weights.raw,approxAt,mul_add,sum_add_distrib,mul_sum]
    rw [add_left_inj]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have u : |W.raw (indicator D a)/J-1| ≤ 0.000000000000001 := D.low_test l m c a
  have y := mul_le_mul o.prime_eval u (abs_nonneg _) zero_le_one
  rw [← abs_mul,mul_sub,mul_one,one_mul] at y
  rw [e,add_div,mul_div_assoc,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add y (o.composite_mean g D l m c a)).trans (by norm_num))
end
end Explicit.Mark.Observable
