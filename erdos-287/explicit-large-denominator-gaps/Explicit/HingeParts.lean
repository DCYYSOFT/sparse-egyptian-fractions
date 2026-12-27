import Explicit.HingeSeed
namespace Explicit.Lattice.Rays
open Finset
noncomputable section
def charge (s : List Point) : ℤ := (s.map fun v => max 0 (2-mass v)).sum
def factorsAt (s : List Point) : Op := (s.map fun v => 1-ray v).prod
def raysAt (s : List Point) : Op := (s.map along).prod

theorem cuts_stable (s : List Point) (h : ∀ v ∈ s, 0 ≤ v) :
    stable (s.foldr cut seed) (charge s) (factorsAt s*initial) := by
  induction s with
  | nil => simpa [charge,factorsAt] using stable_seed
  | cons v s ih =>
    have e := (ih (fun t u => h _ (List.mem_cons_of_mem _ u))).cut
      (h _ List.mem_cons_self) (le_max_left 0 (2-mass v)) (by omega)
    rw [List.foldr_cons,show charge (v::s) = charge s+max 0 (2-mass v) by simp [charge,add_comm],
      show factorsAt (v::s) = (1-ray v)*factorsAt s by rfl,mul_assoc]
    exact e

def topOp := factorsAt odds*initial
theorem numerator_stable : stable numerator 4 topOp := by
  have e : charge odds = 4 := by decide
  rw [← e]
  exact cuts_stable odds (by decide)

theorem grows_stable (s : List Point)
    (h : ∀ v ∈ s, 0 ≤ v ∧ 0 < grade v ∧ 2 ≤ mass v) :
    stable (s.foldr grow numerator) 4 (raysAt s*topOp) := by
  induction s with
  | nil => simpa [raysAt] using numerator_stable
  | cons v s ih =>
    obtain ⟨p,q,r⟩ := h v List.mem_cons_self
    rw [List.foldr_cons,show raysAt (v::s) = along v*raysAt s by rfl,mul_assoc]
    exact (ih (fun t u => h _ (List.mem_cons_of_mem _ u))).grow p q r

theorem parts_stable : stable parts 4 (raysAt evens*topOp) :=
  grows_stable evens (by decide)

theorem full_total (F : Family) (r : ℕ) (x : Point) :
    atPoint (grow 0 F r) x = total F (r+1) x := by
  induction r with
  | zero => simp [total,grow]
  | succ r ih =>
    rw [grow,show ∀ f g, atPoint (f+g) x = atPoint f x+atPoint g x from fun _ _ => rfl,
      translated _ le_rfl,sub_zero,ih,total,total,sum_range_succ _ (r+1),add_comm]
end
end Explicit.Lattice.Rays
