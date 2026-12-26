import LargeGaps.RealMean
namespace LargeGaps
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section
variable {ι κ : Type*} [Fintype ι] {w : ℕ}

def narrow (F : (ι → ℝ) → ℝ) (s : ℝ) :=
  ∀ r, (∀ i, 0 ≤ r i) → F r ≠ 0 → ∑ i, r i ≤ s

theorem narrow_coord {F : (ι → ℝ) → ℝ} {s : ℝ} (hf : narrow F s)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hn : F r ≠ 0) (i : ι) : r i ≤ s :=
  (single_le_sum (f := r) (fun j _ => hr j) (mem_univ i)).trans (hf r hr hn)

theorem narrow_prod {F : (ι → ℝ) → ℝ} {s : ℝ} (hf : narrow F s)
    {N : ℕ} (hN : 1 < N) (r : ι → ℕ) (hr : ∀ i, 0 < r i)
    (hn : realCoeff F (Real.log N)⁻¹ r ≠ 0) : (∏ i, (r i:ℝ)) ≤ (N:ℝ)^s := by
  have lt : (1:ℝ) < N := by exact_mod_cast hN
  have pos := Real.log_pos lt
  have b := hf _ (fun i => mul_nonneg (inv_pos.mpr pos).le
    (Real.log_nonneg (by exact_mod_cast hr i : (1:ℝ) ≤ r i))) (right_ne_zero_of_mul hn)
  rw [← mul_sum,inv_mul_le_iff₀ pos] at b
  have p : (0:ℝ) < ∏ i, (r i:ℝ) := prod_pos fun i _ => by exact_mod_cast hr i
  rw [Real.rpow_def_of_pos (by positivity),← Real.log_le_log_iff p (Real.exp_pos _),
    Real.log_exp,Real.log_prod (fun i _ => by exact_mod_cast (hr i).ne')]
  exact b

theorem log_scale_limit [DecidableEq ι] (hw : (univ : Finset ι).card+1 ≤ w)
    (prime : Bool) (U : Finset κ) (f : κ → ι → SmoothLine) {s : ℝ}
    (hf : narrow (tensorSum U f) s) :
    Tendsto (fun N : ℕ => signedMean prime (cutoff w ⌈(N:ℝ)^s⌉₊) (tensorSum U f)
        (Real.log N)⁻¹ * (Real.log N)^(univ : Finset ι).card)
      atTop (𝓝 (ratio w (univ : Finset ι).card (selector prime) *
        ∫ r, mixedSum U f r ^ 2 ∂orthant ι)) := by
  have h := signed_limit hw prime U f (narrow_coord hf)
    (fun t => cutoff w ⌈Real.exp (s/t)⌉₊) (Eventually.of_forall (fun _ => cutoff_covers _ _))
  have a := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (h.comp (tendsto_inv_atTop_nhdsGT_zero.comp a)).congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp only [Function.comp_apply,div_inv_eq_mul,inv_pow,Real.rpow_def_of_pos
    (show (0:ℝ)<N by exact_mod_cast hn),mul_comm s]
end
end LargeGaps
