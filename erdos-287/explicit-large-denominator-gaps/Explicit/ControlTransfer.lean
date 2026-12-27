import Explicit.ControlFinite
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Distribution Filter
open scoped Topology
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k} (h : a ≠ b) (w : ShortChoice)
theorem control_transfer (m : onset H ≤ M) (c : Clear (scale M) p)
    {G : ℕ → ℝ} {X : ℝ} {E : ℕ → ℝ} (nn : ∀ n, 0 ≤ E n)
    (t : D.ControlAP a (scale M) G X E) :
    let N := scale M
    let e := D.twoOrder h
    |(D.pairWeights l N h).raw (fun n => G (D.F n a)*w.test D N b n) -
      ∑ q ∈ w.markSet N, X/q.totient * D.controlMain l e w N q| ≤
      ∑ n ∈ controlLevels N, copies H n * E n := by
  intro N e
  have y := tendsto_finsetSum (w.markSet N) fun q i =>
    (D.control_limit l e w m c i).const_mul (X/q.totient)
  apply le_of_tendsto (tendsto_const_nhds.sub y).abs
  filter_upwards [eventually_ge_atTop (D.ceiling N)] with B z
  exact D.control_finite l h w m c nn t z

theorem control_scaled (m : onset H ≤ M) (c : Clear (scale M) p)
    {G : ℕ → ℝ} {X : ℝ} {E : ℕ → ℝ} (nn : ∀ n, 0 ≤ E n)
    (t : D.ControlAP a (scale M) G X E) (Y : ℝ)
    (y : X * log (scale M) = D.primeFactor a (scale M)*Y) :
    let N := scale M
    |D.against l m h w G - D.controlCommon l (D.twoOrder h) w m * Y| ≤
      (∑ n ∈ controlLevels N, copies H n * E n)/(D.energy m l).K := by
  intro N
  have kp : 0 < (D.energy m l).K := (D.actual l m).S.kp
  have v := D.log_pos_scale m
  rw [against,pairAvg,div_sub' kp.ne',abs_div,abs_of_pos kp]
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_)
    (D.control_transfer l h w m c nn t)) kp.le
  unfold controlCommon normalMark
  rw [(D.right_two h).1,sum_mul,mul_sum]
  congr 2
  refine sum_congr rfl fun q _ => ?_
  rw [← (div_eq_iff v.ne').mpr y.symm]
  field_simp
end
end Explicit.Design
