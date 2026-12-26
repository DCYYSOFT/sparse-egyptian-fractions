import LargeGaps.LocalProduct
namespace LargeGaps
open Finset
variable {ι : Type*}
noncomputable section

def correction (s : Finset ι) (e t : ℝ) (x y : ι → ℂ) :=
  (1 + ∑ i ∈ s, localU e t (x i) (y i)) / ∏ i ∈ s, localZ t (x i) (y i)

theorem correction_error (s : Finset ι) {e t : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2)
    (he : |e| ≤ 1) (x y : ι → ℂ) (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) :
    ‖correction s e t x y - 1‖ ≤ 192^s.card*t^2 := by
  let f (i) := localZ t (x i) (y i)
  let g (i) := localU e t (x i) (y i)
  have main := (product_error a b f g s
    (fun i hi => (local_z_bounds a b (hx i hi) (hy i hi)).2.1)
    (fun i hi => local_diff a b he (hx i hi) (hy i hi))).2
  have lo : (1/6:ℝ)^s.card ≤ ‖∏ i ∈ s, f i‖ := by
    rw [norm_prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num)
      (fun i hi => (local_z_bounds a b (hx i hi) (hy i hi)).1)
  have pos : 0 < ‖∏ i ∈ s, f i‖ := lt_of_lt_of_le (by positivity) lo
  have nz := norm_pos_iff.mp pos
  change ‖(1 + ∑ i ∈ s, g i)/(∏ i ∈ s, f i)-1‖ ≤ _
  rw [div_sub_one nz,norm_div,div_le_iff₀ pos,norm_sub_rev,← sub_sub]
  apply main.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ 192^s.card*t^2))
  rw [mul_right_comm (192^s.card:ℝ),← mul_pow]
  norm_num
end
end LargeGaps
