import Explicit.Expansion
import Explicit.Residue

namespace Explicit.Design
open Geometry Finset LargeGaps
noncomputable section
variable {k H p : ℕ} (D : Design k H p)

theorem window_count (N d v : ℕ) (h : 0 < d) :
    |(∑ n ∈ D.window N, Sieve.hit d v n) - D.width*N/d| ≤ 2 := by
  have z := D.size_pos
  have a : 0 ≤ D.start*N := by unfold start; positivity
  have b : 0 ≤ D.stop*N := by unfold stop; positivity
  have c := Nat.floor_mono (mul_le_mul_of_nonneg_right D.endpoints.2.2.1.le
    (Nat.cast_nonneg (α := ℝ) N))
  have e := Sieve.hit_count h c v
  let L : ℝ := (⌊D.stop*N⌋₊:ℝ)-⌊D.start*N⌋₊
  have t : |L/d - D.width*N/d| ≤ 1 := by
    rw [← sub_div,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity),one_mul]
    apply le_trans _ (show (1:ℝ) ≤ d by exact_mod_cast h)
    rw [abs_le,width,sub_mul]
    unfold L
    constructor <;> linarith [Nat.floor_le a,Nat.floor_le b,
      Nat.lt_floor_add_one (D.start*N),Nat.lt_floor_add_one (D.stop*N)]
  exact (abs_sub_le _ (L/d) _).trans ((add_le_add e t).trans (by norm_num))

theorem crt_class {ι : Type*} (T : Finset ι) (v r : ι → ℕ)
    (hp : ∀ i, (v i).Prime) (hi : Function.Injective v) :
    ∃ x, ∀ n, (∀ i ∈ T, n ≡ r i [MOD v i]) ↔ n ≡ x [MOD ∏ i ∈ T, v i] := by
  classical
  have c : ∀ i j, i ≠ j → (v i).Coprime (v j) := fun i j h =>
    (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  let x := Nat.chineseRemainderOfFinset r v T (fun i _ => (hp i).ne_zero)
    (fun i _ j _ => c i j)
  refine ⟨x.val,fun n => ⟨fun g => ?_,fun g i m =>
    (g.of_dvd (dvd_prod_of_mem v m)).trans (x.property i m)⟩⟩
  have y := fun i m => (g i m).trans (x.property i m).symm
  rcases le_total n x.val with l|l
  · exact (Nat.modEq_iff_dvd' l).mpr (joint_divisor T c fun i m =>
      (Nat.modEq_iff_dvd' l).mp (y i m))
  · exact ((Nat.modEq_iff_dvd' l).mpr (joint_divisor T c fun i m =>
      (Nat.modEq_iff_dvd' l).mp (y i m).symm)).symm
end
end Explicit.Design
