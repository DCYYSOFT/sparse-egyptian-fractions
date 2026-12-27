import Explicit.QuadCert
import Explicit.Transform
namespace Explicit
open Finset
noncomputable section
def lifted (z : Entry → ℤ) (i : Entry) := (z i:ℝ) / 10000000
def entry (i j : Entry) := (entryInt i j:ℝ)/10000000000
def form (M : Entry → Entry → ℝ) (z : Entry → ℝ) := ∑ i, ∑ j, z i * z j * M i j

theorem form_lifted (z : Entry → ℤ) :
    form entry (lifted z) = (quadInt z:ℝ) / 10^24 := by
  simp only [form,lifted,entry,quadInt,Int.cast_sum,Int.cast_mul,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem l1_lifted (z : Entry → ℤ) : ∑ i, |lifted z i| = (l1Int z:ℝ) / 10000000 := by
  simp only [lifted,l1Int,Int.cast_sum,Int.cast_abs,abs_div,abs_of_pos (show (0:ℝ)<10000000 by norm_num),sum_div]

theorem norm_rest (b : Bool) : ∑ i, |lifted (rest b) i| ≤ 4.3 := by
  rw [l1_lifted]
  have a : (l1Int (rest b):ℝ) ≤ 43000000 := by exact_mod_cast (row_bounds b).2.1
  linarith

theorem bound_rest (b : Bool) : form entry (lifted (rest b)) ≤ (diagInt b:ℝ)/1000000 := by
  rw [form_lifted]
  have a : (quadInt (rest b):ℝ) ≤ (diagInt b:ℝ)*10^18 := by exact_mod_cast quad_bounds b
  linarith

theorem perturb {T : Entry → Entry → ℝ} {e : ℝ} (h : ∀ i j, |T i j - entry i j| ≤ e)
    (z : Entry → ℝ) : form T z ≤ form entry z + (∑ i, |z i|)^2 * e := by
  rw [← sub_le_iff_le_add',form,form,← sum_sub_distrib,sq,sum_mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub,← abs_mul]
  exact (le_abs_self _).trans (by rw [abs_mul (z i*z j)]; exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _))
end
end Explicit
