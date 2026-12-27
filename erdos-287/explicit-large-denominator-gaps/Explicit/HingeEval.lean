import Explicit.FamilyLists
namespace Explicit.Lattice.Rays
open Finset
noncomputable section

def hinge (A : ℤ) : SeqR := fun i => ((A+1-i).toNat:ℝ)
def atPoint (f : Test) (x : Point) := f (hinge x.1) (hinge x.2.1) (hinge x.2.2.1) (hinge x.2.2.2)
def total (F : Family) (n : ℕ) (x : Point) := ∑ r ∈ range n, atPoint (F r) x
def mass : Point →+ ℤ where
  toFun x := x.1+x.2.1+x.2.2.1+x.2.2.2
  map_zero' := by decide
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add];ring

def stable (F : Family) (l : ℤ) (P : Op) :=
  ∀ n : ℕ, ∀ x : Point, mass x < 2*n-l → total F n x = value P x

theorem forward_hinge (A : ℤ) {k : ℤ} (p : 0 ≤ k) :
    forward k.toNat (hinge A) = hinge (A-k) := by
  funext i
  simp only [forward,hinge,Nat.cast_add,Int.toNat_of_nonneg p]
  rw [show A+1-(k+i) = A-k+1-i by ring]

theorem translated (f : Test) {v : Point} (h : 0 ≤ v) (x : Point) :
    atPoint (translate v f) x = atPoint f (x-v) := by
  change 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2.1 ∧ 0 ≤ v.2.2.2 at h
  unfold atPoint translate
  rw [forward_hinge _ h.1,forward_hinge _ h.2.1,forward_hinge _ h.2.2.1,
    forward_hinge _ h.2.2.2]
  rfl

theorem total_cut {v : Point} (h : 0 ≤ v) (F : Family) (n : ℕ) (x : Point) :
    total (cut v F) (n+1) x = total F (n+1) x-total F n (x-v) := by
  unfold total
  rw [sum_range_succ',sum_range_succ' (fun r => atPoint (F r) x)]
  have e (r : ℕ) : atPoint (cut v F (r+1)) x =
      atPoint (F (r+1)) x-atPoint (F r) (x-v) := by
    rw [cut,← translated _ h]
    rfl
  simp_rw [e]
  rw [sum_sub_distrib,cut]
  ring

theorem total_grow {v : Point} (h : 0 ≤ v) (F : Family) (n : ℕ) (x : Point) :
    total (grow v F) (n+1) x = total F (n+1) x+total (grow v F) n (x-v) := by
  have t : cut v (grow v F) = F := by
    funext r
    cases r with
    | zero => rfl
    | succ r => rw [cut,grow,add_sub_cancel_right]
  have u := total_cut h (grow v F) n x
  rw [t] at u
  exact sub_eq_iff_eq_add.mp u.symm
end
end Explicit.Lattice.Rays
