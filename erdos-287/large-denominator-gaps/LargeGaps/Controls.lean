import LargeGaps.BlockControl
namespace LargeGaps
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def afVal (a : ArithmeticFunction ℝ) (n : ℕ) : ℂ := a n

theorem lambda_control :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Finset PrimitiveChar) (R : ℕ), 0 < R → (∀ x ∈ I, x.q ≤ R) →
      ∀ D X : ℕ, R^18 ≤ D → BlockControl I X (afVal (longLambda D)) C := by
  obtain ⟨C,hc,t⟩ := PrimitiveChar.all_energy
  refine ⟨C,hc,?_⟩
  intro I R rp h D X hd
  apply control_of_energy
  intro Y _ z hz
  by_cases q : Y ≤ D
  · have e (n : ℕ) (m : n ∈ Ioc 0 Y) : z n = 0 :=
      norm_le_zero_iff.mp (by simpa [afVal,longLambda_value,(mem_Ioc.mp m).2.trans q] using hz n m)
    unfold PrimitiveChar.energy
    rw [sum_eq_zero (fun x _ => by
      rw [sum_eq_zero (fun n m => by rw [e n m,zero_mul]),norm_zero,zero_pow (by decide : 2 ≠ 0)])]
    exact sq_nonneg _
  apply t I R rp h Y (hd.trans (le_of_not_ge q)) z
  intro n m
  apply (hz n m).trans
  simp only [afVal,Complex.norm_real,Real.norm_eq_abs,longLambda_value]
  split
  · rw [abs_zero]; exact vonMangoldt_nonneg
  exact le_of_eq (abs_of_nonneg vonMangoldt_nonneg)

theorem short_lambda_control {I : Finset PrimitiveChar} {R : ℕ} (h : ∀ x ∈ I, x.q ≤ R)
    (D X : ℕ) : BlockControl I X (afVal (afCut D vonMangoldt)) (R*16) := by
  apply short_control h
  intro Y _
  by_cases e : Y = 0
  · simp [e]
  apply le_trans _ (PrimitiveChar.psi_prefix Y (Nat.pos_of_ne_zero e))
  apply sum_le_sum
  intro n _
  change ‖(↑(if n ≤ D then vonMangoldt n else (0:ℝ)):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  split
  · exact le_of_eq (abs_of_nonneg vonMangoldt_nonneg)
  rw [abs_zero]; exact vonMangoldt_nonneg

theorem mu_control {I : Finset PrimitiveChar} {R D : ℕ} (h : ∀ x ∈ I, x.q ≤ R)
    (hr : R^4 ≤ D) (X : ℕ) :
    BlockControl I X (afVal (longMu D)) (2*(1+Real.log X)^2) := by
  apply long_control h hr (fun n hn => by simp [afVal,longMu_short hn])
  intro Y hy
  simp only [afVal,Complex.norm_real,Real.norm_eq_abs]
  apply (longMu_square D Y).trans
  by_cases t : Y = 0
  · simp [t]
  have p : (1:ℝ) ≤ Y := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr t)
  have l := Real.log_nonneg p
  rw [← pow_mul,show 2*2=4 by decide,mul_comm ((1+Real.log X)^4)]
  have a := Real.log_le_log (by linarith : (0:ℝ)<Y) (Nat.cast_le.mpr hy)
  gcongr
end
end LargeGaps
