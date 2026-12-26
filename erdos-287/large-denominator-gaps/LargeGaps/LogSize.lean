import LargeGaps.SelbergMean
import LargeGaps.VaughanMean
import Mathlib.Analysis.SpecialFunctions.Log.Base
namespace LargeGaps
open Filter
open scoped Topology SchwartzMap
noncomputable section

def logSize (X : ℕ) := 1+Real.log X
def switchAt (X : ℕ) := ⌈logSize X⌉₊^80

theorem logSize_one (X : ℕ) : 1 ≤ logSize X := by
  by_cases z : X = 0
  · simp [z,logSize]
  have e := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z)
  unfold logSize; linarith

theorem logSize_mono {X Y : ℕ} (p : 0 < X) (h : X ≤ Y) : logSize X ≤ logSize Y :=
  add_le_add le_rfl (Real.log_le_log (by positivity) (Nat.cast_le.mpr h))

theorem switch_low (X : ℕ) : logSize X ^ 80 ≤ (switchAt X:ℝ) := by
  have a := logSize_one X
  rw [switchAt,Nat.cast_pow]
  exact pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) _

theorem switch_pos (X : ℕ) : 0 < switchAt X := by
  have l := logSize_one X
  exact pow_pos (Nat.ceil_pos.mpr (zero_lt_one.trans_le l)) _

theorem logSize_limit : Tendsto logSize atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one : ∀ n : ℕ, Real.log n ≤ logSize n)
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem small_log_pow (k : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, (C*Real.log x)^k ≤ x := by
  have u := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have h := u.const_mul (C^k)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop 0]
    with x hx p
  rw [Real.rpow_natCast,Real.rpow_one,← mul_div_assoc,← mul_pow,div_lt_one p] at hx
  exact hx.le

theorem log_levels (U : ℕ) :
    (Nat.log 2 U:ℝ)+1 ≤ (1+1/Real.log 2)*logSize U := by
  have p := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h := Real.natLog_le_logb U 2
  rw [Real.logb] at h
  norm_num at h
  have a := logSize_one U
  unfold logSize at *
  field_simp at h ⊢
  nlinarith
end
end LargeGaps
