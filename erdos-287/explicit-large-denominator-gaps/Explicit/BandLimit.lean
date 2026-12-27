import Explicit.FirstLoss
namespace Explicit.Lattice
open Real Mark Finset Filter Topology
noncomputable section

def band (m : ℕ) (i : Entry) := Ioc ⌊lower i*m⌋₊ ⌊upper i*m⌋₊
def bandSum (m : ℕ) (i : Entry) := ∑ k ∈ band m i, 1/(k:ℝ)

theorem centered_limit {a : ℝ} (h : 0 < a) :
    Tendsto (fun m : ℕ => (harmonic ⌊a*m⌋₊:ℝ)-log m) atTop
      (𝓝 (eulerMascheroniConstant+log a)) := by
  have t := Tendsto.const_mul_atTop h tendsto_natCast_atTop_atTop
  have u := tendsto_nat_floor_atTop.comp t
  have v := (tendsto_nat_floor_div_atTop.comp t).log one_ne_zero
  rw [log_one] at v
  have w := ((tendsto_harmonic_sub_log.comp u).add v).add_const (log a)
  rw [add_zero] at w
  apply w.congr'
  filter_upwards [eventually_gt_atTop 0,u.eventually (eventually_gt_atTop 0)] with m p q
  change 0 < ⌊a*(m:ℝ)⌋₊ at q
  simp only [Function.comp_apply]
  rw [log_div (by positivity) (by positivity),log_mul h.ne' (by positivity)]
  ring

theorem band_limit {i : Entry} (h : 5 ≤ i.val) :
    Tendsto (fun m => bandSum m i) atTop (𝓝 (log (upper i/lower i))) := by
  obtain ⟨a,b,_⟩ := band_data h
  have t : 0 < lower i := by linarith
  have v := (centered_limit (t.trans b)).sub (centered_limit t)
  rw [add_sub_add_left_eq_sub,← log_div (t.trans b).ne' t.ne'] at v
  apply v.congr
  intro m
  have e := Nat.floor_mono (mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg (α := ℝ) m))
  rw [sub_sub_sub_cancel_right]
  simp only [bandSum,band,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc le_rfl e)]
  apply sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ioc]
  omega
end
end Explicit.Lattice
