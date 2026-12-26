import LargeGaps.CharHead
namespace LargeGaps
open Finset Filter
open scoped SchwartzMap Topology
noncomputable section

theorem char_mean (ψ : 𝓢(ℝ,ℂ)) (X : ℕ → ℕ) (w : ∀ᶠ N : ℕ in atTop, WindowRange ψ N (X N))
    (fixed : ∀ x : PrimitiveChar, x.χ ≠ 1 →
      Tendsto (fun N => ‖primeProbe ψ N (X N) x‖ / (X N*logSize (X N))) atTop (𝓝 0))
    {B ε : ℝ} (hb : 1 ≤ B) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ I : Finset PrimitiveChar, (∀ x ∈ I, x.q^200 ≤ X N ∧ x.χ ≠ 1) →
      (∑ x ∈ I, charCost B x * ‖primeProbe ψ N (X N) x‖) ≤ ε*(X N*logSize (X N)) := by
  obtain ⟨K,hk,b⟩ := shell_estimate ψ hb
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (2*K)
  rw [mul_zero] at t
  obtain ⟨j,jp,u⟩ := ((eventually_ge_atTop 1).and (t.eventually (gt_mem_nhds (half_pos he)))).exists
  have l : Tendsto X atTop atTop := tendsto_atTop_mono' atTop
    (w.mono (fun _ a => a.le)) tendsto_id
  have p : ∀ᶠ N : ℕ in atTop, 0 < (X N:ℝ)*logSize (X N) := by
    filter_upwards [w] with N e
    exact mul_pos (by exact_mod_cast e.pos.trans_le e.le) (zero_lt_one.trans_le (logSize_one _))
  have a := char_head B (shellTop j) (fun N x => ‖primeProbe ψ N (X N) x‖)
    _ p fixed (half_pos he)
  filter_upwards [a,l.eventually b,w,p] with N head z h pos I hi
  let f := fun x => charCost B x * ‖primeProbe ψ N (X N) x‖
  let P := fun x : PrimitiveChar => x.q^200 ≤ X N ∧ x.χ ≠ 1
  let Y := (X N:ℝ)*logSize (X N)
  have v := shell_tail f P (mul_nonneg hk.le pos.le)
    (fun k kp J m => z h kp m) j jp (I.filter (fun x => ¬x.q ≤ shellTop j))
    (fun x m => ⟨lt_of_not_ge (mem_filter.mp m).2,hi x (mem_filter.mp m).1⟩)
  have d := head (I.filter (fun x => x.q ≤ shellTop j))
    (fun x m => ⟨(mem_filter.mp m).2,(hi x (mem_filter.mp m).1).2⟩)
  rw [← sum_filter_add_sum_filter_not I (fun x => x.q ≤ shellTop j)]
  apply (add_le_add d v).trans
  change ε/2*Y+2*(K*Y)*(1/2)^j ≤ ε*Y
  linarith only [mul_le_mul_of_nonneg_right u.le (show 0 ≤ Y from pos.le)]
end
end LargeGaps
