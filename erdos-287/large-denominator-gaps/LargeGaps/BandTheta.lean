import LargeGaps.LogBand
import LargeGaps.Delog
namespace LargeGaps
open Finset Filter
open scoped Topology
noncomputable section
variable {a b : ℝ}

def bandTheta (a b : ℝ) (N : ℕ) :=
  ∑ n ∈ window a b N with n.Prime, Real.log n

theorem band_theta (ap : 0 < a) (ab : a < b) :
    Tendsto (fun N : ℕ => bandTheta a b N / N) atTop (𝓝 (b-a)) := by
  have m := fixed_interval (q := 1) (a := 0) (by decide) ap (ap.trans ab) 0 0
  simp only [Nat.totient_one,Nat.cast_one,div_one,add_zero] at m
  apply m.congr
  intro N
  have e (x : ℝ) : thetaAP 1 0 x = ∑ n ∈ Icc 0 ⌊x⌋₊ with n.Prime, Real.log n := by
    simp [thetaAP,Nat.ModEq,Nat.mod_one]
  rw [e,e,← sum_sdiff_eq_sub (filter_subset_filter _ (Icc_subset_Icc_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_right ab.le (Nat.cast_nonneg N)))))]
  unfold bandTheta
  congr 2
  ext n
  simp only [window,Finset.mem_sdiff,mem_filter,mem_Icc,mem_Ioc,Nat.zero_le,true_and]
  by_cases hn : n.Prime <;> simp [hn] <;> omega

theorem band_theta_scaled (ap : 0 < a) (ab : a < b) {c : ℝ} (cp : 0 < c) :
    Tendsto (fun N : ℕ => bandTheta a b N * Real.log (c*N) / (N*Real.log N))
      atTop (𝓝 (b-a)) := by
  simpa only [div_mul_div_comm,mul_one] using (band_theta ap ab).mul (log_rel cp)
end
end LargeGaps
