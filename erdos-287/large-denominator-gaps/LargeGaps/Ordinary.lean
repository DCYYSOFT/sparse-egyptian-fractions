import LargeGaps.LineSize
import LargeGaps.Collect
import LargeGaps.SmallError
namespace LargeGaps.Lines
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {w c : ℕ} {L : Lines ι}
variable {a b s : ℝ}

def sumSquare (L : Lines ι) (w c : ℕ) (a b : ℝ) (H : (ι → ℝ) → ℝ) (N : ℕ) :=
  ∑ n ∈ sample w c a b N, sieveSum (L.eval n) H (Real.log N)⁻¹ ^ 2

theorem wide_cutoff (hw : (univ : Finset ι).card+1 ≤ w)
    (U : Finset κ) (f : κ → ι → SmoothLine) (hs : s ≤ 2)
    (h : narrow (tensorSum U f) s) (prime : Bool) :
    Tendsto (fun N : ℕ => signedMean prime (cutoff w (N^2)) (tensorSum U f)
      (Real.log N)⁻¹ * Real.log N ^ Fintype.card ι) atTop
      (𝓝 (ratio w (Fintype.card ι) (selector prime) * ∫ r, mixedSum U f r ^ 2 ∂orthant ι)) := by
  have h2 : narrow (tensorSum U f) 2 := fun r hr hn => (h r hr hn).trans hs
  simpa only [card_univ,Real.rpow_two,← Nat.cast_pow,Nat.ceil_natCast] using
    log_scale_limit hw prime U f h2

theorem Screen.ordinary (sc : L.Screen w c) (ha : 0 < a) (ab : a < b)
    (hw : (univ : Finset ι).card+1 ≤ w) (U : Finset κ) (f : κ → ι → SmoothLine)
    (hs : 0 ≤ s) (hu : 2*s < 1) (h : narrow (tensorSum U f) s) :
    Tendsto (fun N : ℕ => L.sumSquare w c a b (tensorSum U f) N *
      Real.log N ^ Fintype.card ι / N) atTop
      (𝓝 ((b-a)/modulus w * (ratio w (Fintype.card ι) 0 *
        ∫ r, mixedSum U f r ^ 2 ∂orthant ι))) := by
  let H := tensorSum U f
  let E := fun N : ℕ => L.sumSquare w c a b H N -
    (b-a)*N/modulus w * signedMean false (cutoff w (N^2)) H (Real.log N)⁻¹
  obtain ⟨K,hk,bound⟩ := tensor_bound U f h
  have e := normalized_error (by positivity) hu (multBase ι+1) (Fintype.card ι) (2*K^2)
    (by positivity) E (by
      filter_upwards [sc.isolated_eventually ha (ha.trans ab),eventually_gt_atTop 1] with N hi hn
      apply (sc.sample_bound ha.le ab.le hi H (Real.log N)⁻¹).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (paired_total _ bound h hn) (by positivity))
  have u := (wide_cutoff hw U f (by linarith : s ≤ 2) h false).const_mul ((b-a)/modulus w)
  have v := e.add u
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with N hp
  unfold E H
  have nz : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring
end
end LargeGaps.Lines
