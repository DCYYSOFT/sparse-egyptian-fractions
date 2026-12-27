import Explicit.LongClass
import Explicit.OscMass
import Explicit.WindowCompare
import LargeGaps.FullCycle
namespace Explicit.Design
open Geometry Real Finset LargeGaps
open scoped Classical
noncomputable section
variable {k H p B q T N : ℕ} {ι : Type*} (D : Design k H p)
variable (E : ι → Label k) (a : Label k)

def longPeriod (q N : ℕ) := Nat.factorial (D.modulus * (N^6*q))

theorem long_period_pos (q N : ℕ) : 0 < D.longPeriod q N := Nat.factorial_pos _

theorem long_period_dvd (qp : 0 < q) {r : ℕ} (rp : 0 < r) (le : r ≤ N^6) :
    D.modulus * (r*q) ∣ D.longPeriod q N :=
  Nat.dvd_factorial (Nat.mul_pos (Nat.zero_lt_of_lt D.range_c) (Nat.mul_pos rp qp))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le))

theorem long_count (f : D.controlPool B q → Pick ι)
    (v : q = 1 ∨ q.Prime) (u : q.Coprime D.modulus)
    (d : D.modulus * (jointMod (underlying (D.controlPool B q)) f*q) ∣ T) :
    (∑ n ∈ D.fullGrid T, if q ∣ D.F n a then
      (if hits (D.pulled E n) (D.controlPool B q) f then (1:ℝ) else 0) else 0) =
      T / (D.modulus * (jointMod (underlying (D.controlPool B q)) f*q) : ℕ) := by
  obtain ⟨x,h⟩ := D.long_class E f a v u
  have qp : 0 < q := v.elim (fun e => e.symm ▸ Nat.one_pos) Nat.Prime.pos
  have mp := Nat.mul_pos (show 0 < D.modulus from Nat.zero_lt_of_lt D.range_c)
    (Nat.mul_pos (joint_pos (underlying_prime _) f) qp)
  rw [← cycle_count x mp d,fullGrid,sum_filter,← sum_boole]
  apply sum_congr rfl
  intro n _
  simp only [← h]
  split_ifs <;> first | rfl | tauto
end
end Explicit.Design
