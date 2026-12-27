import Explicit.Amplify
import Explicit.RampCost
namespace Explicit.Mark
open Real Finset MeasureTheory LargeGaps Design
noncomputable section
variable {ι : Type*} [Fintype ι] {H : ℕ} (R : ι → RampData)
variable (h : 10000 ≤ H) (l : 1940400 ≤ log H)

def gain := ∏ i, (R i).amplitude
def rampPacket := amplify (rampTensor R h l) (gain R)
theorem gain_pos : 0 < gain R := prod_pos fun i _ => (R i).amp_pos

theorem gain_remove (g : ι → ℝ) :
    (gain R:ℂ) * (∏ i, ((g i/(R i).amplitude:ℝ):ℂ)) = ∏ i, (g i:ℂ) := by
  rw [gain,Complex.ofReal_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul,mul_div_cancel₀ _ (R i).amp_pos.ne']

theorem packet_inverse (y : ι → ℝ) (u : ∀ i, 0 ≤ y i) :
    (rampPacket R h l).inverse y = ∏ i, ((R i).shape (1000*H) (y i):ℂ) := by
  rw [rampPacket,amp_inverse,ramp_inverse R h l y u]
  exact gain_remove R (fun i => (R i).shape (1000*H) (y i))

theorem packet_mixed (y : ι → ℝ) (u : ∀ i, 0 ≤ y i) :
    (rampPacket R h l).mixed y = (-1:ℂ)^Fintype.card ι *
      ∏ i, ((R i).gradient (1000*H) (y i):ℂ) := by
  rw [rampPacket,amp_mixed,ramp_mixed R h l y u,mul_left_comm]
  exact congrArg (fun t => (-1:ℂ)^Fintype.card ι * t)
    (gain_remove R (fun i => (R i).gradient (1000*H) (y i)))

theorem packet_cost (m : Fintype.card ι ≤ 2) :
    Integrable (loneWeight (rampPacket R h l) H) ∧
    (∫ z, loneWeight (rampPacket R h l) H z) ≤ (H:ℝ)^(7000*H) := by
  have a : (10000:ℝ) ≤ H := by exact_mod_cast h
  have b : (10:ℝ)^73 ≤ H := by
    rw [← log_le_log_iff (by positivity) (by linarith : (0:ℝ) < H),log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have e : gain R ≤ (H:ℝ)^2 := by
    refine (prod_le_prod₀ (fun i _ => (R i).amp_pos.le)
      (fun i _ => (show (R i).amplitude ≤ H by unfold RampData.amplitude;linarith [(R i).cap]))).trans ?_
    rw [prod_const,card_univ]
    exact pow_le_pow_right₀ (by linarith) m
  obtain ⟨i,v⟩ := ramp_cost R h l m
  rw [rampPacket,amp_weight _ _ _ (gain_pos R).le,integral_const_mul]
  refine ⟨i.const_mul _,(mul_le_mul e v (integral_nonneg (weight_pos _ _)) (sq_nonneg _)).trans ?_⟩
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)
end
end Explicit.Mark
