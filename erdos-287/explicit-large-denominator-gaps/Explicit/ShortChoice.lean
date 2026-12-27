import Explicit.Restore
namespace Explicit.Mark
open Geometry Real Finset
noncomputable section
structure ShortChoice where
  j : Entry
  allowed : control j
  square : Bool
namespace ShortChoice
variable (w : ShortChoice)
def left := if w.square then z w.j else s w.j
def right := z w.j
def top := if w.square ∨ w.j.val < 5 then 0 else upper w.j
def factor (N F : ℕ) := if w.square then (1:ℝ) else marks N F w.j
def target := if w.square then 1/z w.j else main w.j
def test {k H p : ℕ} (D : Design k H p) (N : ℕ) (b : Label k) (n : ℕ) :=
  w.factor N (D.F n b) * D.shortAt N b w.left n * D.shortAt N b w.right n

theorem target_bound : |w.target| ≤ 100 := by
  unfold target
  split
  · have e : (10000000:ℝ) ≤ second w.j := by exact_mod_cast (intervals w.j).1
    have p := eps_pos.trans (supported w.j).1
    rw [abs_of_pos (by positivity),div_le_iff₀ p,z]
    linarith
  exact (main_bound _).trans (by norm_num)

theorem support : w.left+w.right+w.top ≤ 0.496451750 := by
  have g : ∀ j : Entry, control j →
      first j + second j + (if j.val < 5 then 0 else hi j * 100000) ≤ 496451750 ∧
      2*second j ≤ 496451750 := by
    unfold control
    decide +kernel
  obtain ⟨a,b⟩ := g w.j w.allowed
  by_cases e : w.square = true
  · have t : 2*(second w.j:ℝ) ≤ 496451750 := by exact_mod_cast b
    simp only [left,right,top,e,ite_true,true_or,z]
    linarith
  simp only [left,right,top,e,Bool.false_eq_true,ite_false,false_or,z,s,upper]
  split
  next h =>
    rw [ite_eq_left h] at a
    have t : (first w.j:ℝ)+second w.j+0 ≤ 496451750 := by exact_mod_cast a
    linarith
  next h =>
    rw [ite_eq_right h] at a
    have t : (first w.j:ℝ)+second w.j+hi w.j*100000 ≤ 496451750 := by exact_mod_cast a
    linarith
end ShortChoice
end
end Explicit.Mark
