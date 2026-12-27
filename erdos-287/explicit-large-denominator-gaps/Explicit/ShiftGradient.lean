import Explicit.ShiftValue
import Explicit.RampShiftEnergy
namespace Explicit.Mark
open Real Finset LargeGaps MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ι → RampData)
variable {H : ℕ} (h : 10000 ≤ H) (l : 1940400 ≤ log H) (i : ι) {t : ℝ}
def moved (j : ℕ) (i : ι) (t : ℝ) (k : ι) :=
  if k = i then (R k).shiftGrad j t else (R k).gradient j
def movedMass (j : ℕ) (i : ι) (t : ℝ) (k : ι) :=
  ∫ x in Set.Ioi (0:ℝ), (moved R j i t k x)^2

theorem moved_prod (j : ℕ) (t : ℝ) (x : ι → ℝ) :
    (∏ k, (R k).gradient j (x k)) - (∏ k, (R k).gradient j (advance i t x k)) =
      ∏ k, moved R j i t k (x k) := by
  let v := ∏ k ∈ univ.erase i, (R k).gradient j (x k)
  have a : (∏ k ∈ univ.erase i, (R k).gradient j (advance i t x k)) = v :=
    prod_congr rfl fun k m => by simp [advance,(mem_erase.mp m).1]
  have b : (∏ k ∈ univ.erase i, moved R j i t k (x k)) = v :=
    prod_congr rfl fun k m => by simp [moved,(mem_erase.mp m).1]
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun k => (R k).gradient j (advance i t x k)) (mem_univ i),
    ← mul_prod_erase _ (fun k => moved R j i t k (x k)) (mem_univ i),a,b]
  simp only [advance,ite_true,moved,RampData.shiftGrad,sub_mul,v]

theorem moved_energy (u : 0 ≤ t) :
    (∫ x, ((rampPacket R h l).mixed x - (rampPacket R h l).mixed (advance i t x))^2 ∂orthant ι) =
      ((∏ k, movedMass R (1000*H) i t k:ℝ):ℂ) := by
  have v : (∏ k, movedMass R (1000*H) i t k) =
      ∫ x, ∏ k, (moved R (1000*H) i t k (x k))^2 ∂orthant ι := by
    unfold orthant movedMass
    rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
      (fun k y => (moved R (1000*H) i t k y)^2)]
  rw [v,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Design.orthant_nn ι] with x g
  rw [packet_mixed R _ _ x g,packet_mixed R _ _ _ (advance_nonneg i u g),
    ← mul_sub,mul_pow,← pow_mul,mul_comm (Fintype.card ι) 2,pow_mul]
  simp only [neg_sq,one_pow,one_mul,← Complex.ofReal_prod,← Complex.ofReal_sub,
    moved_prod,prod_pow,Complex.ofReal_pow]
end
end Explicit.Mark
