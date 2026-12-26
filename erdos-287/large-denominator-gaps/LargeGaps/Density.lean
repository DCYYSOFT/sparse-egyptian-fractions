import LargeGaps.EulerTail
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*} {w : ℕ}

def density (d : ℕ) (e : ℝ) (p : Above w) :=
  (1-(d:ℝ)/(p.val-e))/(1-1/(p.val:ℝ))^d

theorem local_at_one (s : Finset ι) {e : ℝ} (he : |e| ≤ 1) (p : Above w) :
    factor s e (fun _ _ => 1) (fun _ _ => 1) p = (density s.card e p : ℂ) := by
  let t := 1/(p.val:ℝ)
  have tp : t ≤ 1/2 := above_half p
  have hp : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.1.ne_zero
  have a : 1-(t:ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (1:ℝ)-t ≠ 0)
  have b : localZ t 1 1 = 1-(t:ℂ) := by
    unfold localZ
    simp only [mul_one]
    rw [mul_div_cancel_right₀ _ a]
  have c : localU e t 1 1 = -1/((p.val:ℂ)-e) := by
    have d : (p.val:ℂ) - e ≠ 0 := by
      have h : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.property.1.two_le
      exact_mod_cast (by linarith [le_abs_self e] : (p.val:ℝ)-e ≠ 0)
    unfold localU linear t
    push_cast
    rw [eq_div_iff d]
    field_simp
    ring
  unfold factor correction density
  change (1 + ∑ _ ∈ s, localU e t 1 1)/(∏ _ ∈ s, localZ t 1 1) = _
  rw [sum_const,prod_const,nsmul_eq_mul,b,c]
  unfold t
  push_cast
  ring

theorem same_density (d : ℕ) (p : Above w) :
    density d 1 p = density (d+1) 0 p := by
  have h : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.property.1.two_le
  have a : (p.val:ℝ) ≠ 0 := by linarith
  have b : (p.val:ℝ)-1 ≠ 0 := by linarith
  have c : 1-1/(p.val:ℝ) ≠ 0 := by linarith [above_half p]
  unfold density
  rw [pow_succ,sub_zero,Nat.cast_add,Nat.cast_one]
  field_simp
  ring
end
end LargeGaps
