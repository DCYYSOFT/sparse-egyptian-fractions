import LargeGaps.HitClass
import Mathlib.Data.Int.CardIntervalMod
namespace LargeGaps
open Finset
noncomputable section

def window (a b : ℝ) (N : ℕ) := Ioc ⌊a*N⌋₊ ⌊b*N⌋₊

theorem mem_window {a b : ℝ} {N n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    n ∈ window a b N ↔ a*N < n ∧ (n:ℝ) ≤ b*N := by
  rw [window,mem_Ioc,Nat.floor_lt (by positivity)]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨h,(Nat.le_floor_iff (by positivity :
      0 ≤ b*(N:ℝ))).mp g⟩
  · exact fun h => ⟨h.1,Nat.le_floor h.2⟩

theorem count_residue {d l u : ℕ} (hd : 0 < d) (h : l ≤ u) (v : ℕ) :
    |(((Ioc l u).filter (fun n => n ≡ v [MOD d])).card:ℝ) - ((u:ℝ)-l)/d| ≤ 1 := by
  let f := fun n : ℕ => ((n:ℚ)-v)/d
  have e : f l ≤ f u := by unfold f; gcongr
  have z := Nat.Ioc_filter_modEq_card l u hd v
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono e))] at z
  have a : (((Ioc l u).filter (fun n => n ≡ v [MOD d])).card:ℝ) =
      (⌊f u⌋:ℝ) - (⌊f l⌋:ℝ) := by exact_mod_cast z
  have b : |((⌊f u⌋:ℚ)-(⌊f l⌋:ℚ)) - ((u:ℚ)-l)/d| ≤ 1 := by
    rw [show ((u:ℚ)-l)/d = f u - f l by unfold f; ring,abs_le]
    constructor <;> linarith [Int.floor_le (f u),Int.lt_floor_add_one (f u),
      Int.floor_le (f l),Int.lt_floor_add_one (f l)]
  rw [a]
  have hcast := (Rat.cast_le (K := ℝ)).mpr b
  push_cast at hcast
  exact hcast

theorem window_count {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (N : ℕ)
    {d : ℕ} (hd : 0 < d) (v : ℕ) :
    |(((window a b N).filter (fun n => n ≡ v [MOD d])).card:ℝ) - (b-a)*N/d| ≤ 2 := by
  have bn := ha.trans hab
  have q : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h := count_residue hd (Nat.floor_mono (mul_le_mul_of_nonneg_right hab
    (Nat.cast_nonneg N))) v
  let x := b*(N:ℝ)
  let y := a*(N:ℝ)
  have e : |((⌊x⌋₊:ℝ)-⌊y⌋₊)/d - (b-a)*N/d| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (d:ℝ)),div_le_iff₀ (by positivity),abs_le]
    unfold x y
    constructor <;> linarith [Nat.floor_le (by positivity : 0 ≤ b*(N:ℝ)),
      Nat.floor_le (by positivity : 0 ≤ a*(N:ℝ)),Nat.lt_floor_add_one (a*(N:ℝ)),
      Nat.lt_floor_add_one (b*(N:ℝ))]
  exact (abs_sub_le _ _ _).trans ((add_le_add h e).trans (by norm_num))
end
end LargeGaps
