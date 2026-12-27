import Explicit.OffUnit
namespace Explicit
open Finset
noncomputable section

def along (l u : ℝ) (q r : ℕ) (g : ℕ → ℝ) :=
  ∑ n ∈ (Ioc ⌊l⌋₊ ⌊u⌋₊).filter (fun n => n ≡ r [MOD q]), g n

theorem affine_sum {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) {A : ℕ} (ha : 0 < A)
    (b q x : ℕ) (g : ℕ → ℝ) :
    along l u q x (fun n => g (A*n+b)) =
      along (A*l+b) (A*u+b) (A*q) (A*x+b) g := by
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have mem (n : ℕ) : A*n+b ∈ Ioc ⌊A*l+b⌋₊ ⌊A*u+b⌋₊ ↔ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊ := by
    rw [mem_Ioc,mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity),
      Nat.floor_lt hl,Nat.le_floor_iff hu]
    push_cast
    simp only [add_lt_add_iff_right,add_le_add_iff_right,mul_lt_mul_iff_right₀ ha',
      mul_le_mul_iff_right₀ ha']
  unfold along
  apply sum_bij (fun n _ => A*n+b)
  · intro n h
    exact mem_filter.mpr ⟨(mem n).mpr (mem_filter.mp h).1,((mem_filter.mp h).2.mul_left' A).add_right b⟩
  · intro n _ m _ t
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel t)
  · intro y h
    obtain ⟨t,v⟩ := mem_filter.mp h
    have z := (Nat.floor_lt (by positivity : 0 ≤ (A:ℝ)*l+b)).mp (mem_Ioc.mp t).1
    have by' : b ≤ y := by
      have z0 : (b:ℝ) ≤ A*l+b := le_add_of_nonneg_left (by positivity)
      exact_mod_cast z0.trans z.le
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le by'
    rw [add_comm] at hw
    subst y
    have m := Nat.ModEq.add_right_cancel' b v
    have r : A ∣ w := ((m.of_dvd (dvd_mul_right A q)).dvd_iff dvd_rfl).mpr (dvd_mul_right _ _)
    obtain ⟨n,rfl⟩ := r
    exact ⟨n,mem_filter.mpr ⟨(mem n).mp t,Nat.ModEq.mul_left_cancel' ha.ne' m⟩,rfl⟩
  · intros; rfl
end
end Explicit
