import Explicit.ZeroPool
namespace Explicit.Local
open LargeGaps Finset
noncomputable section
variable {ι : Type*} {H : ℕ} {t : ℝ}

theorem prime_split (s : Finset ι) (x y : ι → ℂ) (p : Above (H^2)) (b : 10000 ≤ H)
    (prime : Bool) (m : s.card + prime.toNat = H) (a : 0 ≤ t)
    (hx : ∀ i ∈ s, 0 ≤ (x i).re) (hy : ∀ i ∈ s, 0 ≤ (y i).re) :
    LargeGaps.factor s (selector prime) (phases x t) (phases y t) p =
      (density H 0 p:ℂ) * ratioAt s (phases x t p) (phases y t p) H (1/p.val) := by
  have c : (H:ℝ)*(1/p.val) ≤ 1/2 := by
    rw [mul_one_div,div_le_div_iff₀ (by exact_mod_cast p.property.1.pos) (by norm_num),one_mul]
    exact_mod_cast (show H*2 ≤ p.val by nlinarith [p.property.2])
  have d : (s.card:ℝ)+selector prime = H := by
    have u : selector prime = (prime.toNat:ℝ) := by cases prime <;> simp [selector]
    rw [u]; exact_mod_cast m
  have r := le_trans (le_abs_self _) (selector_le prime)
  have e := correction_split s (fun _ => 1) (fun _ => 1) d (by positivity) (above_half p) r c
    (by simp) (by simp)
  have z := local_at_one s (selector_le prime) p
  unfold LargeGaps.factor at *
  rw [e] at z
  simp only [shift,rawShift,sub_self,mul_zero,zero_div,sum_const_zero,add_zero,prod_const_one,
    div_one,mul_one] at z
  rw [correction_split s (phases x t p) (phases y t p) d (by positivity) (above_half p) r c
    (fun i hi => pWave_bound p.property.1.pos (hx i hi) a)
    (fun i hi => pWave_bound p.property.1.pos (hy i hi) a),z]
  have eq : density s.card (selector prime) p = density H 0 p := by
    conv => rhs; arg 1; rw [← m]
    cases prime
    · rfl
    · exact same_density s.card p
  rw [eq]
  rfl
end
end Explicit.Local
