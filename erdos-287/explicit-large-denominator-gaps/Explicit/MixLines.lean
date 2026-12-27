import Explicit.LongSum
namespace Explicit.Mark
open Real Design Finset
noncomputable section
def mixLine (a : Bool) : RampData :=
  if a then shortLine (271437000/10^9) (by norm_num [eps]) (by norm_num)
  else shortLine (225014750/10^9) (by norm_num [eps]) (by norm_num)
def mixLines (a b : Bool) : Fin 2 → RampData := ![mixLine a,mixLine b]
theorem mix_unit (a : Bool) : (mixLine a).stretch = 1 := by cases a <;> rfl
theorem mix_units (a b : Bool) : ∀ x, (mixLines a b x).stretch = 1 := by
  intro x; fin_cases x
  · exact mix_unit a
  · exact mix_unit b

theorem mix_fits (a b : Bool) : Fits (mixLines a b) := by
  have h (i : Bool) : (mixLine i).edge/(mixLine i).stretch ≤ Explicit.Oscillation.reach := by
    cases i <;> norm_num [mixLine,shortLine,Explicit.Oscillation.reach]
  intro i
  fin_cases i
  · exact h a
  · exact h b

abbrev MixIndex := Bool × Bool
def share (x : Bool) : ℝ := if x then 0.97 else 0.03
def massMix (x : MixIndex) := share x.1 * share x.2
theorem mix_nonneg (x : MixIndex) : 0 ≤ massMix x := by
  unfold massMix share;split_ifs <;> norm_num
theorem mix_total : ∑ x : MixIndex, massMix x = 1 := by
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,massMix,share]

def singleMix (j : ℕ) (x : MixIndex) := pairEnergy j (mixLine x.1) (mixLine x.2)
def energyMix (j : ℕ) := ∑ x : MixIndex, massMix x * singleMix j x

theorem mix_close {j : ℕ} (a : 0 < j) : |energyMix j-yMain| ≤ 2/10^20 := by
  have b := (mixLine true).energy_close (mixLine true) a (mix_unit _) (mix_unit _) le_rfl
  have c := (mixLine true).energy_close (mixLine false) a (mix_unit _) (mix_unit _)
    (by norm_num [mixLine,shortLine])
  have d := (mixLine false).energy_close (mixLine false) a (mix_unit _) (mix_unit _) le_rfl
  have e : pairEnergy j (mixLine false) (mixLine true) =
      pairEnergy j (mixLine true) (mixLine false) := by
    unfold pairEnergy; simp_rw [mul_comm]
  simp only [energyMix,Fintype.sum_prod_type,Fintype.sum_bool,massMix,share,
    Bool.false_eq_true,↓reduceIte,singleMix,e,yMain]
  rw [show (mixLine true).edge = 271437000/10^9 by rfl] at b c
  rw [show (mixLine false).edge = 225014750/10^9 by rfl] at d
  rw [abs_le] at *
  constructor <;> linarith
end
end Explicit.Mark
