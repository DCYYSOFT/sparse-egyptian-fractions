import Explicit.ClosedCount
namespace Explicit.Lattice.Rays
open Finset
noncomputable section
abbrev Test := SeqR → SeqR → SeqR → SeqR → ℝ
def Multi (f : Test) : Prop :=
  (∀ y z w, Sampled (fun x => f x y z w)) ∧
  (∀ x z w, Sampled (fun y => f x y z w)) ∧
  (∀ x y w, Sampled (fun z => f x y z w)) ∧
  (∀ x y z, Sampled (fun w => f x y z w))
def exponential (t : ℝ) : SeqR := fun i => t^i
def probe (f : Test) (x y z w : ℝ) := f (exponential x) (exponential y) (exponential z) (exponential w)

variable {f g : Test}
theorem Multi.ext (p : Multi f) (q : Multi g) (h : ∀ x y z w, probe f x y z w = probe g x y z w) :
    f = g := by
  funext i j k l
  refine (p.1 j k l).ext (q.1 j k l) (fun x => ?_) i
  refine (p.2.1 _ k l).ext (q.2.1 _ k l) (fun y => ?_) j
  refine (p.2.2.1 _ _ l).ext (q.2.2.1 _ _ l) (fun z => ?_) k
  exact (p.2.2.2 _ _ _).ext (q.2.2.2 _ _ _) (h x y z) l

theorem Multi.add (p : Multi f) (q : Multi g) : Multi (f+g) :=
  ⟨fun _ _ _ => (p.1 _ _ _).add (q.1 _ _ _),
   fun _ _ _ => (p.2.1 _ _ _).add (q.2.1 _ _ _),
   fun _ _ _ => (p.2.2.1 _ _ _).add (q.2.2.1 _ _ _),
   fun _ _ _ => (p.2.2.2 _ _ _).add (q.2.2.2 _ _ _)⟩

theorem Multi.sub (p : Multi f) (q : Multi g) : Multi (f-g) :=
  ⟨fun _ _ _ => (p.1 _ _ _).sub (q.1 _ _ _),
   fun _ _ _ => (p.2.1 _ _ _).sub (q.2.1 _ _ _),
   fun _ _ _ => (p.2.2.1 _ _ _).sub (q.2.2.1 _ _ _),
   fun _ _ _ => (p.2.2.2 _ _ _).sub (q.2.2.2 _ _ _)⟩

theorem multi_quad (r : ℕ) : Multi (quad r) := by
  unfold Multi
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro i j k
    unfold quad
    apply Sampled.expectation
    intro n y
  · exact (((Sampled.diff n y).right _).right _).right _
  · exact (((Sampled.diff n y).scale _).right _).right _
  · exact ((Sampled.diff n y).scale _).right _
  · exact (Sampled.diff n y).scale _
end
end Explicit.Lattice.Rays
