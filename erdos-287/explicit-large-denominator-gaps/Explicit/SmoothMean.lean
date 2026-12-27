import Explicit.SmoothScale
namespace Explicit.Design
open Geometry LargeGaps Mark Real Finset
noncomputable section
variable {k H p M q : ℕ} {up : Bool} (D : Design k H p) (l : 1940400 ≤ log H)
variable (e : Order k H 2) (i : Fin 2) (R S : Fin 2 → RampData) (W : D.PairWindow up)

theorem radius_fits (h : Fits R) : radius R ≤ 1 := by
  rw [radius,Fin.sum_univ_two]
  have a := h 0
  have b := h 1
  unfold Explicit.Oscillation.reach at a b
  unfold delta
  linarith

theorem energy_cap {j : ℕ} (a : 0 < j) (v : ∀ i, (R i).stretch = 1) :
    (∏ i, pairEnergy j (R i) (S i)) ∈ Set.Icc (0:ℝ) 10201 := by
  have t (i) := (R i).pair_range (S i) a
  have b (i) : pairEnergy j (R i) (S i) ≤ 101 :=
    (t i).2.trans (by rw [v i];exact (R i).reciprocal.2)
  rw [Fin.prod_univ_two]
  exact ⟨mul_nonneg (t _).1 (t _).1,
    (mul_le_mul (b _) (b _) (t _).1 (by norm_num)).trans (by norm_num)⟩

set_option maxHeartbeats 800000
theorem smooth_mean (m : onset H ≤ M) (h : Fits R) (g : Fits S)
    (v : ∀ i, (R i).stretch = 1) :
    |D.smoothSum l e i R S W (scale M) 1/(D.energy m l).K -
      ∏ i, pairEnergy (1000*H) (R i) (S i)| ≤ 1/10^40 := by
  have y := D.sheet_cycle l e R S i m (by linarith [radius_fits R h,radius_fits S g])
  have a := D.attached_estimate l e R S m false (by simp)
  simp only [show Bool.false.toNat = 0 from rfl,Nat.sub_zero] at a
  have b : ((1:ℕ):ℝ) ≤ exp (log (scale M)/10^70) := by
    rw [Nat.cast_one];exact one_le_exp (by have := D.log_pos_scale m;positivity)
  have z := D.smooth_scale l e i R S W m h g (Or.inl rfl) (Nat.coprime_one_left _) b
    (V := D.pairMain l e R S false (scale M)) (by rw [Nat.cast_one,div_one]; exact y) (by positivity) a
  simp only [Nat.cast_one,div_one] at z
  let E := ∏ i, pairEnergy (1000*H) (R i) (S i)
  have c : E ∈ Set.Icc (0:ℝ) 10201 := energy_cap R S D.smooth_order v
  apply (abs_sub_le _ (D.windowRatio W*E) _).trans
  apply (add_le_add z le_rfl).trans
  change _ + |D.windowRatio W*E-E| ≤ _
  rw [show D.windowRatio W*E-E = (D.windowRatio W-1)*E by ring,abs_mul,abs_of_nonneg c.1]
  exact (add_le_add le_rfl (mul_le_mul (D.ratio_close W) c.2 c.1 (by norm_num))).trans (by norm_num)

theorem smooth_forced (m : onset H ≤ M) (h : Fits R)
    (v : q.Prime) (u : ¬q ∣ D.modulus) (b : q ∈ tinyPrimes (scale M)) {V E B : ℝ}
    (eq : D.cycleSum l e R R i (scale M) q = (D.longPeriod q (scale M):ℝ)/D.modulus/q * V)
    (bp : 0 < B) (ep : 0 ≤ E)
    (t : B*|V-D.multiplierAt H (log (scale M))⁻¹*(D.sectionCore l 2*E)| ≤
      D.multiplierAt H (log (scale M))⁻¹*D.sectionCore l 2) :
    D.forcedSum l e R i (scale M) q/(D.energy m l).K ≤
      2*E/q + 2*(1/B)*(1/q) + (1/(q:ℝ))^2/10^100 := by
  let W := D.pairWindow true
  have nb := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp b).1).2).trans
    (Nat.floor_le (exp_pos _).le)
  have a := D.smooth_scale l e i R R W m h h (Or.inr v) (v.coprime_iff_not_dvd.mpr u)
    nb eq bp t
  have n : 0 < scale M := by have := (onset_room D.large m).1;omega
  have z := (D.sandwich W n (D.selectedLong e i q
    (D.pairedAt e (D.sheet l e R) (D.sheet l e R) (scale M))) (by
      intro x; unfold selectedLong pairedAt; split
      · exact mul_self_nonneg _
      · exact le_rfl)).1 rfl
  apply (div_le_div_of_nonneg_right z (D.actual l m).S.kp.le).trans
  apply (sub_le_iff_le_add.mp (abs_le.mp a).2).trans
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right (D.ratio_bounds W).2
    (by positivity : 0 ≤ E/(q:ℝ))]
end
end Explicit.Design
