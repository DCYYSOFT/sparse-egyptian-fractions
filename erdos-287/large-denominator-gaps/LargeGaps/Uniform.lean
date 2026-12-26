import LargeGaps.Normalize
import LargeGaps.Majorant
namespace LargeGaps
open Filter Finset
open scoped Topology
variable {ι : Type*}

theorem divided_majorant (w : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x y : ℂ, 1 ≤ x.re → 1 ≤ y.re →
      ‖dividedPair w x y t‖ ≤ C*(‖x‖^2*‖y‖^2) := by
  obtain ⟨C,hc,h⟩ := pair_majorant
  refine ⟨C / (1/6)^(below w).card,by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with t a ht x y hx hy
  have tp : 0 < t := ht
  have lo : (1/6:ℝ)^(below w).card ≤ ∏ p ∈ below w, ‖basicFactor x y t p‖ := by
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => by norm_num)
    intro p _
    have b : 1/(p.val:ℝ) ≤ 1/2 := above_half (w := 0) ⟨p.val,p.property,p.property.pos⟩
    exact (local_z_bounds (by positivity) b (pWave_bound p.property.pos (by linarith : 0 ≤ x.re) tp.le)
      (pWave_bound p.property.pos (by linarith : 0 ≤ y.re) tp.le)).1
  rw [dividedPair,norm_div,norm_prod,div_mul_eq_mul_div,← mul_assoc]
  exact div_le_div₀ (by positivity) (a x y hx hy) (by positivity) lo

theorem normalized_majorant (w : ℕ) (s : Finset ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : ℝ, |e| ≤ 1 →
      ∀ x y : ι → ℂ, (∀ i ∈ s, 1 ≤ (x i).re) → (∀ i ∈ s, 1 ≤ (y i).re) →
      ‖normalized w s e x y t‖ ≤ C * ∏ i ∈ s, (‖x i‖^2*‖y i‖^2) := by
  obtain ⟨C,hc,h⟩ := divided_majorant w
  refine ⟨C^s.card * Real.exp (∑' p : Above w, tailBound s.card p),by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with t a ht e he x y hx hy
  have tp : 0 < t := ht
  have b := (factor_bound (w := w) s he (phases x t) (phases y t)
    (fun p i hi => pWave_bound p.property.1.pos (zero_le_one.trans (hx i hi)) tp.le)
    (fun p i hi => pWave_bound p.property.1.pos (zero_le_one.trans (hy i hi)) tp.le)).2
  have m := prod_le_prod₀ (s := s) (fun i _ => norm_nonneg _)
    (fun i hi => a (x i) (y i) (hx i hi) (hy i hi))
  rw [prod_mul_distrib,prod_const] at m
  rw [normalized,norm_mul,norm_prod,mul_right_comm (C^s.card)]
  exact mul_le_mul m b (by positivity) (by positivity)
end LargeGaps
