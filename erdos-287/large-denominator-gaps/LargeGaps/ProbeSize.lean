import LargeGaps.PhaseEstimate
import LargeGaps.ProbeAP
namespace LargeGaps
open Finset Filter Lines
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} {s : ℝ} {H : (ι → ℝ) → ℝ}

theorem probe_size (M : ℕ) (hs : s ≤ 1/1000) (h : narrow H s) :
    ∀ᶠ N : ℕ in atTop, ∀ f : cutoff w (N^2) → Pick ι, pairedCoeff H (Real.log N)⁻¹ f ≠ 0 →
      (M * jointMod (underlying _) f)^200 ≤ N := by
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (M^400)] with N n m f nz
  let q := jointMod (underlying _) f
  have a : (q:ℝ) ≤ (N:ℝ)^(2*s) :=
    (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (paired_size h n f nz)).2
  have b : q^400 ≤ N := by
    have t := pow_le_pow_left₀ (by positivity) a 400
    rw [← Real.rpow_mul_natCast (by positivity)] at t
    have l : (1:ℝ) ≤ N := by exact_mod_cast n.le
    have z := Real.rpow_le_rpow_of_exponent_le l (show 2*s*(400:ℕ) ≤ (1:ℝ) by norm_num; linarith)
    rw [Real.rpow_one] at z
    exact_mod_cast t.trans z
  change (M*q)^200 ≤ N
  have u : ((M*q)^200)^2 ≤ N^2 := by
    rw [← pow_mul,show 200*2 = 400 by decide,mul_pow,sq N]
    exact Nat.mul_le_mul m b
  generalize (M*q)^200 = k at u ⊢
  nlinarith
end
end LargeGaps
