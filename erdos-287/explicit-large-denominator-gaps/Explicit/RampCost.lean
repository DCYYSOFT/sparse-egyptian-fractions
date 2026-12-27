import Explicit.SmallTensor
import Explicit.RampTensor
namespace Explicit.Mark
open Real Finset MeasureTheory LargeGaps FourierTransform Design
noncomputable section
variable {ι : Type*} [Fintype ι] {H : ℕ}
theorem light_cost (h : 10000 ≤ H) (m : Fintype.card ι ≤ 2) (F : ι → Controlled H) :
    let f := fun i => embed (F i).toSmoothLine
    Integrable (loneWeight (tensor f) H) ∧
    (∫ z, loneWeight (tensor f) H z) ≤ (H:ℝ)^(6000*H) := by
  intro f
  let g := fun i => heavyLine H (f i)
  have u : Integrable (fun x : ι → ℝ => ∏ i, g i (x i)) :=
    Integrable.fintype_prod (μ := fun _ : ι => (MeasureTheory.volume : Measure ℝ))
      (f := g) (fun i => inflation_int _ _)
  have b := u.const_mul (3:ℝ)
  have t : Integrable (loneWeight (tensor f) H) := by
    apply b.mono' (weight_meas _ _)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_pos _ _ _)]
    exact small_tensor H m f x
  refine ⟨t,(integral_mono t b (small_tensor H m f)).trans ?_⟩
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ) g]
  have y : (10000:ℝ) ≤ H := by exact_mod_cast h
  refine (mul_le_mul (by linarith : (3:ℝ) ≤ H)
    (prod_le_prod₀ (fun i _ => inflation_nn (𝓕⁻ (f i)) (128*H+2))
      (fun i _ => cost_of_controlled (F i) h (by omega : 128*H+2+2 ≤ 1000*H)))
    (prod_nonneg fun i _ => inflation_nn _ _) (Nat.cast_nonneg _)).trans ?_
  rw [prod_const,card_univ,lineCap,← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by nlinarith)

theorem ramp_cost (R : ι → RampData) (h : 10000 ≤ H) (l : 1940400 ≤ log H)
    (m : Fintype.card ι ≤ 2) :
    Integrable (loneWeight (rampTensor R h l) H) ∧
    (∫ z, loneWeight (rampTensor R h l) H z) ≤ (H:ℝ)^(6000*H) := by
  obtain ⟨i,b⟩ := light_cost h m (fun j => (R j).controlled h l)
  obtain ⟨u,v⟩ := divide_cost _ H i
  exact ⟨u,v.trans b⟩
end
end Explicit.Mark
