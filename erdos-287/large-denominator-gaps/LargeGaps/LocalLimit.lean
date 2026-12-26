import LargeGaps.Correction
import Mathlib.Topology.Algebra.InfiniteSum.Basic
namespace LargeGaps
open Filter Finset
open scoped Topology
variable {ι α : Type*}

set_option maxHeartbeats 600000 in
theorem correction_limit {l : Filter α} (s : Finset ι) {e t : ℝ}
    (a : 0 ≤ t) (b : t ≤ 1/2) (he : |e| ≤ 1) (x y : α → ι → ℂ)
    (hx : ∀ i ∈ s, Tendsto (fun n => x n i) l (𝓝 1))
    (hy : ∀ i ∈ s, Tendsto (fun n => y n i) l (𝓝 1)) :
    Tendsto (fun n => correction s e t (x n) (y n)) l
      (𝓝 (correction s e t (fun _ => 1) (fun _ => 1))) := by
  have d := (local_den a b (x := 1) (by simp)).2.2
  have de : 1-(e:ℂ)*t ≠ 0 := by
    rw [mul_comm]
    exact (local_den a b (x := e) (by simpa)).2.2
  have nz : localZ t 1 1 ≠ 0 := by
    unfold localZ
    rw [one_mul]
    exact div_ne_zero (mul_ne_zero d d) d
  unfold correction
  apply Tendsto.div _ _ (prod_ne_zero_iff.mpr fun _ _ => nz)
  · apply tendsto_const_nhds.add
    apply tendsto_finsetSum
    intro i hi
    unfold localU linear
    exact (tendsto_const_nhds.mul (((hx i hi).add (hy i hi)).neg.add
      ((hx i hi).mul (hy i hi)))).div tendsto_const_nhds de
  · apply tendsto_finsetProd
    intro i hi
    unfold localZ
    have u := (tendsto_const_nhds (x := (1:ℂ))).sub
      (tendsto_const_nhds (x := (t:ℂ)) |>.mul (hx i hi))
    have v := (tendsto_const_nhds (x := (1:ℂ))).sub
      (tendsto_const_nhds (x := (t:ℂ)) |>.mul (hy i hi))
    have w := (tendsto_const_nhds (x := (1:ℂ))).sub
      (tendsto_const_nhds (x := (t:ℂ)) |>.mul ((hx i hi).mul (hy i hi)))
    exact (u.mul v).div w (by rw [one_mul]; exact d)
end LargeGaps
