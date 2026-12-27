import Explicit.PairLayer
namespace Explicit.Design
open Real Geometry Products Finset Mark Distribution
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b) (w : ShortChoice) (g : Mesh)
variable (o : Observable) {C : ℝ}

theorem pair_total (r : D.Rectangles l m h w g C) :
    |D.against l m h w (boxTotal g (1000*H) o.eval (scale M)) -
      C * o.totalVolume g (1000*H)| ≤ 1/10^47 := by
  have e : D.against l m h w (boxTotal g (1000*H) o.eval (scale M)) =
      ∑ d ∈ Icc 2 (2*10^70), D.against l m h w (boxLayer g (1000*H) o.eval (scale M) d) := by
    simp only [against,pairAvg,Weights.raw,boxTotal,sum_mul,mul_sum,← sum_div]
    rw [sum_comm]
  rw [e,Observable.totalVolume]
  refine (sum_scale_error _ _ _ _ (fun d i => D.pair_layer_error l m h w g o r
    (mem_Icc.mp i).1 (mem_Icc.mp i).2)).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right g.mesh_count (by positivity)).trans ?_
  rw [mul_left_comm (exp (10^74)) 1000,mul_left_comm _ 1000]
  exact (mul_le_mul_of_nonneg_left (mesh_room D.large l m)
    (by norm_num : (0:ℝ) ≤ 1000)).trans (by norm_num)

theorem pair_approx (r : D.Rectangles l m h w g C)
    (f : |D.pairAvg l m h (fun n => indicator D a n * w.test D (scale M) b n) - C| ≤ 1/10^15) :
    |D.pairAvg l m h (fun n => o.approxAt g D (scale M) a n * w.test D (scale M) b n) -
      o.meshMain g (1000*H)*C| ≤ 2/10^15 := by
  have e : D.pairAvg l m h (fun n => o.approxAt g D (scale M) a n * w.test D (scale M) b n) =
      o.eval primeValue * D.pairAvg l m h (fun n => indicator D a n * w.test D (scale M) b n) +
      D.against l m h w (boxTotal g (1000*H) o.eval (scale M)) := by
    simp only [against,pairAvg,Weights.raw,Observable.approxAt,add_mul,mul_add,sum_add_distrib,
      add_div,← mul_div_assoc,mul_sum]
    rw [add_left_inj]
    exact congrArg (fun z : ℝ => z/(D.energy m l).K) (sum_congr rfl fun _ _ => by ring)
  have y := mul_le_mul o.prime_eval f (abs_nonneg _) zero_le_one
  rw [← abs_mul,mul_sub,one_mul] at y
  rw [e,Observable.meshMain,add_mul,mul_comm (o.totalVolume _ _) C,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add y (D.pair_total l m h w g o r)).trans (by norm_num))
end
end Explicit.Design
