import LargeGaps.SectionSupport
namespace LargeGaps
open Finset MeasureTheory
noncomputable section
variable {a T ε : ℝ} {J : ℕ}

def primary (n J : ℕ) (a T : ℝ) :=
  (baseEnergy/a)^n * ∑ p ∈ boxes (Fin n) J T, boxMass p

def sliced (n d J : ℕ) (a T : ℝ) :=
  (baseEnergy/a)^n * sectionMass (Fin n) (Fin d) J T

def unitEnergy (a : ℝ) (J : ℕ) := baseEnergy/a * binTotal J

theorem unit_pos (ha : 0 < a) (hj : 0 < J) : 0 < unitEnergy a J :=
  mul_pos (div_pos baseEnergy_pos ha) (zero_lt_one.trans_le (total_one hj))

theorem primary_upper (n J : ℕ) (ha : 0 < a) (T : ℝ) :
    primary n J a T ≤ unitEnergy a J ^ n := by
  rw [primary,unitEnergy,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_pos baseEnergy_pos ha).le _)
  simpa using mass_upper (Fin n) J T

theorem primary_lower {n : ℕ} (ha : 0 < a) (hj : 0 < J) (ht : 0 < T)
    (he : (n:ℝ)*J ≤ T*ε) :
    (1-ε)*unitEnergy a J ^ n ≤ primary n J a T := by
  rw [primary,unitEnergy,mul_pow,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_pos baseEnergy_pos ha).le _)
  simpa using mass_lower (Fin n) hj ht (ε := ε) (by simpa)

theorem sliced_upper (n d J : ℕ) (ha : 0 < a) (T : ℝ) :
    sliced n d J a T ≤ ((J:ℝ)^d)^2 * unitEnergy a J ^ n := by
  rw [sliced,unitEnergy,mul_pow,mul_left_comm (((J:ℝ)^d)^2)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_pos baseEnergy_pos ha).le _)
  simpa using section_upper (Fin n) (Fin d) J T

theorem sliced_lower {n d : ℕ} (ha : 0 < a) (hj : 0 < J) (ht : 0 < T)
    (h : (d:ℝ)*2^J ≤ T/2) (he : (n:ℝ)*J ≤ T/2*ε) :
    (1-ε)*((J:ℝ)^d)^2 * unitEnergy a J ^ n ≤ sliced n d J a T := by
  rw [sliced,unitEnergy,mul_pow,mul_left_comm ((1-ε)*_)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_pos baseEnergy_pos ha).le _)
  have u := section_lower (ι := Fin n) (κ := Fin d) hj ht (ε := ε) (by simpa) (by simpa)
  simp only [Fintype.card_fin] at u
  exact le_trans (le_of_eq (by ring)) u

theorem primary_eq (n J : ℕ) (ha : 0 < a) (T : ℝ) :
    (∫ r, mixedSum (boxes (Fin n) J T) (boxLine ha) r ^ 2 ∂orthant (Fin n)) =
      primary n J a T := by simp only [box_energy,primary,Fintype.card_fin]

theorem sliced_eq (n d J : ℕ) (ha : 0 < a) (T : ℝ) :
    (∫ r, mixedSum (projected (Fin n) (Fin d) J T) (sectionLine ha) r ^ 2 ∂orthant (Fin n)) =
      sliced n d J a T := by simp only [section_energy,sliced,sectionMass,Fintype.card_fin]
end
end LargeGaps
