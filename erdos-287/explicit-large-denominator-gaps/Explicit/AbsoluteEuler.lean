import Explicit.RealEuler
import LargeGaps.RawBound
namespace Explicit
open Finset LargeGaps
noncomputable section
variable {ι : Type*} {H w : ℕ} {L t e : ℝ}

theorem zeta_upper (h : 3 ≤ L) : ‖riemannZeta ((1+L⁻¹:ℝ):ℂ)‖ ≤ 2*L := by
  have p : 0 < L := by linarith
  have u : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have a := zeta_regular (s := ((1+L⁻¹:ℝ):ℂ)) (by rw [Complex.ofReal_re];simp [p])
  rw [Complex.norm_of_nonneg (by positivity),Complex.ofReal_add,Complex.ofReal_one,
    add_sub_cancel_left,Complex.ofReal_inv,inv_inv] at a
  have b := norm_sub_norm_le (riemannZeta (1+(L:ℂ)⁻¹)) (L:ℂ)
  rw [Complex.norm_of_nonneg p.le] at b
  rw [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_inv]
  linarith

def asPrime (q : Above w) : Nat.Primes := ⟨q.val,q.property.1⟩

theorem raw_majorant (s : Finset ι) (x y : ι → ℂ) (q : Above w) (m : s.card ≤ H)
    (a : 0 < t) (b : |e| ≤ 1) (hx : ∀ i ∈ s, 1 ≤ (x i).re) (hy : ∀ i ∈ s, 1 ≤ (y i).re) :
    ‖raw s e x y t q.val‖ ≤ (1+eulerTerm t (asPrime q))^(6*H) := by
  let u := eulerTerm t (asPrime q)
  have g : 0 ≤ u := (euler_pos a _).1
  rw [raw]
  apply (norm_add_le _ _).trans
  rw [norm_one]
  apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ u) (6*H))
  apply add_le_add_right
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi =>
    localU_wave q a b (hx i hi) (hy i hi)).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  change (s.card:ℝ)*(6*u) ≤ 6*H*u
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m) g]
end
end Explicit
