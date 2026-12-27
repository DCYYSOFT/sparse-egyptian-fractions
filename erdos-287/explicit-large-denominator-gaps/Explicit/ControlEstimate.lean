import Explicit.ControlPool
namespace Explicit.Design
open Geometry LargeGaps Real Filter Mark Finset Distribution
noncomputable section
variable {k H p M q : ℕ} (D : Design k H p) (l : 1940400 ≤ log H) (e : Order k H 2)
variable (w : ShortChoice)
theorem control_estimate (m : onset H ≤ M) (c : Clear (scale M) p)
    (u : q ∈ w.markSet (scale M)) :
    let C := D.multiplierAt (H-1) (log (scale M))⁻¹
    10^100 * |D.controlMain l e w (scale M) q -
      C*(D.sectionCore l 2*w.baseEnergy (1000*H))| ≤ C*D.sectionCore l 2 := by
  intro C
  by_cases a : q = 1
  · subst q
    simp only [controlMain,Nat.not_prime_one,false_and,dite_false]
    have t := D.attached_estimate l e w.leftLine w.rightLine m true (by simp)
    dsimp only at t
    rw [Fin.prod_univ_one] at t
    exact (mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ)^100 ≤ 10^200)
      (abs_nonneg _)).trans t
  obtain ⟨b,h,v⟩ := w.mark_scale D m c (e (.inr 0)) u a
  have f := And.intro b (D.forbidden_large b h)
  rw [controlMain,dite_eq_left f]
  exact D.mark_estimate l e w.leftLine w.rightLine ⟨q,f⟩ m h v

def normalMark (m : onset H ≤ M) (q : ℕ) :=
  D.primeFactor (e (.inr 0)) (scale M)*D.controlMain l e w (scale M) q /
    (log (scale M)*(D.energy m l).K)

theorem normal_estimate (m : onset H ≤ M) (c : Clear (scale M) p)
    (u : q ∈ w.markSet (scale M)) :
    10^100 * |D.normalMark l e w m q - omitRatio p*w.baseEnergy (1000*H)| ≤ omitRatio p := by
  let a := e (.inr 0)
  have y := D.log_pos_scale m
  have r := (exp_pos _).trans D.endpoints.1
  have z := scale_pos D.large m
  have b := D.S.slope_pos a
  have v := Nat.totient_pos.mpr (D.base_pos a)
  have t : 0 < D.primeFactor a (scale M) := by unfold primeFactor; positivity
  have x := mul_le_mul_of_nonneg_left (D.control_estimate l e w m c u) t.le
  rw [mul_left_comm,← abs_of_pos t,← abs_mul,mul_sub,abs_of_pos t,
    ← mul_assoc (D.primeFactor _ _) (D.multiplierAt _ _),
    ← mul_assoc (D.primeFactor _ _) (D.multiplierAt _ _),D.prime_scale a m] at x
  have k : 0 < log (scale M)*(D.energy m l).K := mul_pos y (D.actual l m).S.kp
  rw [normalMark,div_sub' k.ne',abs_div,abs_of_pos k,← mul_div_assoc,div_le_iff₀ k,
    D.K_eq l m]
  unfold a at x
  convert x using 1 <;> ring_nf
end
end Explicit.Design
