import Explicit.Design
namespace Explicit.Design
open Geometry Sieve Finset Real
noncomputable section
variable {k H p M : ℕ} (D : Design k H p)
def sizeFactor := (K H:ℝ)*D.P
def start := 1.000000025 / D.sizeFactor
def stop := 1.00000005 / D.sizeFactor
def width := D.stop-D.start
def window (N : ℕ) := Ioc ⌊D.start*N⌋₊ ⌊D.stop*N⌋₊

theorem size_pos : 0 < D.sizeFactor :=
  mul_pos (by exact_mod_cast D.S.pos) (by exact_mod_cast D.P_pos)

theorem width_eq : D.width = 1/(40000000 * D.sizeFactor) := by
  rw [width,start,stop,← sub_div]
  ring

theorem denominator_bound :
    40000000 * D.sizeFactor < exp ((H:ℝ)^5) := by
  have h := D.large
  have a := (Nat.cast_le.mpr (width_bound h D.size D.S)).trans_lt (Sieve.exp_bound h)
  rw [sizeFactor,← mul_assoc]
  simpa only [P,Nat.cast_mul,Nat.cast_ofNat] using a

theorem endpoints :
    exp (-((H:ℝ)^5)) < D.width ∧ D.width < D.start ∧ D.start < D.stop ∧ D.stop < 1 := by
  have r : 10000000 ≤ D.sizeFactor := by
    have t : (1:ℝ) ≤ D.P := by exact_mod_cast D.P_pos
    exact (K_lower D.large).trans (le_mul_of_one_le_right (by positivity) t)
  have p := D.size_pos
  have a : exp (-((H:ℝ)^5)) < D.width := by
    rw [width_eq,exp_neg,one_div]
    exact (inv_lt_inv₀ (exp_pos _) (by positivity)).mpr D.denominator_bound
  refine ⟨a,?_,?_,?_⟩ <;> simp only [width,start,stop] <;> field_simp <;> linarith

theorem domain {N n : ℕ} :
    n ∈ D.window N ↔ D.start * N < n ∧ (n:ℝ) ≤ D.stop * N := by
  have m := D.size_pos
  rw [window,mem_Ioc,Nat.floor_lt (by unfold start; positivity),
    Nat.le_floor_iff (by unfold stop; positivity)]

theorem at_scale (h : onset H ≤ M) :
    40000000*K H*D.P ≤ scale M := by
  have t := D.denominator_bound.trans (onset_room D.large h).2
  rw [sizeFactor,← mul_assoc] at t
  exact_mod_cast t.le
end
end Explicit.Design
