import Explicit.ControlTransfer
namespace Explicit.Design
open Geometry Real Mark Finset LargeGaps Distribution
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable {a b : Label k} (h : a ≠ b) (w : ShortChoice)
theorem control_scaled_level (m : onset H ≤ M) (a : Label k) {n : ℕ}
    (i : n ∈ controlLevels (scale M)) :
    D.baseMod a*n ∈ Icc 1 (maxLevel (scale M)) := by
  obtain ⟨t,y⟩ := mem_Icc.mp i
  exact mem_Icc.mpr ⟨Nat.mul_pos (D.base_pos a) t,
    scaled_level D m a ((Nat.cast_le.mpr y).trans (Nat.floor_le (by positivity)))⟩

def controlErr (a : Label k) (N n : ℕ) :=
  apError N p (D.endpoint a N D.start) (D.endpoint a N D.stop) (D.baseMod a*n)

theorem control_prime_ap (m : onset H ≤ M) (a : Label k) :
    D.ControlAP a (scale M) (fun x => thetaWeight x/log (scale M))
      (D.primeFactor a (scale M)/log (scale M)) (D.controlErr a (scale M)) := by
  intro n i r g b _ j
  have v := mem_Icc.mp (D.control_scaled_level m a i)
  let _ : NeZero (D.baseMod a*n) := ⟨Nat.ne_of_gt v.1⟩
  have s := design_span D m a
  have y := prime_ap v.2 b g (span_mod D.large m s v.2) s.ord
  rw [show D.endpoint a (scale M) D.stop - D.endpoint a (scale M) D.start =
    D.S.slope a * (D.width*scale M) by unfold endpoint width;ring,
    Nat.totient_mul j,Nat.cast_mul,← div_div] at y
  have t := D.log_pos_scale m
  unfold along at *
  rw [← sum_div,div_right_comm (D.primeFactor _ _),← sub_div,abs_div,abs_of_pos t]
  exact (div_le_self (abs_nonneg _) (by linarith [log_ten D.large m])).trans y

theorem control_prime (m : onset H ≤ M) (c : Clear (scale M) p) :
    |D.pairAvg l m h (fun n => indicator D a n*w.test D (scale M) b n) -
      D.controlCommon l (D.twoOrder h) w m| ≤ 1/10^15 := by
  have g := D.control_scaled l h w m c (fun n => ap_nn _ _ _ _ _) (D.control_prime_ap m a) 1
    (by rw [div_mul_cancel₀ _ (D.log_pos_scale m).ne',mul_one])
  rw [mul_one] at g
  have r := ap_cost D.large m c (design_span D m a) (D.base_pos a) (controlLevels (scale M))
    (fun _ i => D.control_scaled_level m a i)
  have z := relative_cost D.large m (D.relative_all m l (D.energy m l).K (by simp))
  have y := (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 10^18)).trans z
  have k : 0 < (D.energy m l).K := (D.actual l m).S.kp
  refine (abs_sub_le _ _ _).trans ((add_le_add (D.control_theta l m h w) g).trans ?_)
  refine le_trans (b := (1:ℝ)/10^50 + 1/10^18) (add_le_add le_rfl ?_) (by norm_num)
  rw [div_le_div_iff₀ k (by norm_num),one_mul,mul_comm]
  exact y
end
end Explicit.Design
