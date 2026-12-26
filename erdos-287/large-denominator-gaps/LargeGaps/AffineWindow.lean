import LargeGaps.PrimeTest
namespace LargeGaps
open Finset Design
noncomputable section
def shiftWindow (a b : ℝ) (v N : ℕ) := Ioc ⌊a*N+v⌋₊ ⌊b*N+v⌋₊

def thetaWindow (a b : ℝ) (v N q x : ℕ) :=
  ∑ n ∈ shiftWindow a b v N with n ≡ x [MOD q], logPrime n

theorem mem_shiftWindow {a b : ℝ} {v N n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    n ∈ shiftWindow a b v N ↔ a*N+v < n ∧ (n:ℝ) ≤ b*N+v := by
  rw [shiftWindow,mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity)]

theorem affine_window {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {A : ℕ} (p : 0 < A)
    (B N q x : ℕ) :
    ((window a b N).filter fun n => n ≡ x [MOD q]).image (fun n => A*n+B) =
      (shiftWindow (A*a) (A*b) B N).filter (fun n => n ≡ A*x+B [MOD A*q]) := by
  have t (n : ℕ) : A*n+B ∈ shiftWindow (A*a) (A*b) B N ↔ n ∈ window a b N := by
    rw [mem_shiftWindow (by positivity) (by positivity),mem_window ha.le hb.le]
    push_cast
    rw [add_lt_add_iff_right,add_le_add_iff_right,mul_assoc,mul_assoc,
      mul_lt_mul_iff_right₀ (by positivity),mul_le_mul_iff_right₀ (by positivity)]
  ext n
  simp only [mem_image,mem_filter]
  constructor
  · rintro ⟨y,⟨hy,eq⟩,rfl⟩
    exact ⟨(t y).mpr hy,(eq.mul_left' A).add_right B⟩
  rintro ⟨hn,eq⟩
  have big := ((mem_shiftWindow (by positivity) (by positivity)).mp hn).1
  have sm : B ≤ n := by exact_mod_cast (show (B:ℝ) ≤ n by linarith [show 0 ≤ (A:ℝ)*a*N by positivity])
  have h : n-B ≡ A*x [MOD A*q] := by
    apply Nat.ModEq.add_right_cancel' B
    rw [Nat.sub_add_cancel sm]
    exact eq
  have d : A ∣ n-B := Nat.modEq_zero_iff_dvd.mp
    ((h.of_dvd (dvd_mul_right A q)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right A x)))
  obtain ⟨y,hy⟩ := d
  rw [hy] at h
  have e : A*y+B = n := by rw [← hy,Nat.sub_add_cancel sm]
  exact ⟨y,⟨(t y).mp (e.symm ▸ hn),Nat.ModEq.mul_left_cancel' p.ne' h⟩,e⟩
end
end LargeGaps
