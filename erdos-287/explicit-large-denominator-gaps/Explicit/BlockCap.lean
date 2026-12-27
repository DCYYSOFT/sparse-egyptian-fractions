import Explicit.Cert
namespace Explicit
open Finset ZMod
noncomputable section
def major (j : Freq) := (cap j.val:ℝ)/100000
theorem major_low (j : Freq) (m : j ∈ modes) : 0.017 ≤ major j := by
  have p : 0 < j.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero j).mpr (mem_erase.mp m).1)
  have h : (1700:ℝ) ≤ cap j.val := by exact_mod_cast cap_positive _ p (val_lt j)
  unfold major
  linarith

theorem block_cap (j : Freq) (m : j ∈ modes) :
    ‖hat (marker startSet) j‖ ≤ major j := by
  have p : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr (mem_erase.mp m).1
  have h : (rsum cx j:ℝ)^2 + (rsum cy j:ℝ)^2 ≤ (7*((cap j.val:ℝ)*100-750))^2 := by
    exact_mod_cast cert j p
  let z := ∑ x ∈ startSet, approxRoot (ix x j)
  have hz : ‖z‖^2 ≤ (7*(major j-0.000075))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [z,Complex.re_sum,Complex.im_sum,approxRoot,ratPoint,← sum_div]
    simp only [rsum,Int.cast_sum] at h
    unfold major
    linarith only [h]
  have hz' : ‖z‖ ≤ 7*(major j-0.000075) := by nlinarith [major_low j m]
  have t := (norm_le_norm_sub_add (∑ x ∈ startSet, phase x j) z).trans
    (add_le_add (approx_error j) hz')
  rw [marker_hat,norm_div,Complex.norm_ofNat]
  linarith

def sigma (j : Freq) : ℝ := if j = 0 then 0.01714 else 0.003879

def rates : Envelope where
  c := major
  s := sigma
  pos j := by unfold sigma; split <;> norm_num
  low := major_low
  high j m := by rw [sigma,ite_eq_right (mem_erase.mp m).1]; norm_num
  block := block_cap
end
end Explicit
