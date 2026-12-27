import Explicit.SortedKnot
namespace Explicit.Lattice.Rays
noncomputable section
variable {α β : Type*} [LinearOrder α]

def network (f : α → α → α → α → β) (i j k l : α) :=
  let u := min i j
  let v := max i j
  let w := min k l
  let z := max k l
  f (min u w) (min (max u w) (min v z)) (max (max u w) (min v z)) (max v z)

theorem network_order (f : α → α → α → α → β) (i j k l : α)
    (p : α → α → α → α → Prop) (Q : β → Prop)
    (h : ∀ u v w z, p u v w z → u ≤ v → v ≤ w → w ≤ z → Q (f u v w z))
    (a : p i j k l)
    (s : ∀ u v w z, p u v w z → p v u w z)
    (t : ∀ u v w z, p u v w z → p u w v z)
    (r : ∀ u v w z, p u v w z → p u v z w) :
    Q (network f i j k l) := by
  have b : p (min i j) (max i j) k l := by
    rcases le_total i j with e|e
    · rwa [min_eq_left e,max_eq_right e]
    · rw [min_eq_right e,max_eq_left e];exact s _ _ _ _ a
  have c : p (min i j) (max i j) (min k l) (max k l) := by
    rcases le_total k l with e|e
    · rwa [min_eq_left e,max_eq_right e]
    · rw [min_eq_right e,max_eq_left e];exact r _ _ _ _ b
  suffices g : ∀ u v w z, u ≤ v → w ≤ z → p u v w z →
      Q (f (min u w) (min (max u w) (min v z)) (max (max u w) (min v z)) (max v z)) from g _ _ _ _ min_le_max min_le_max c
  intro u v w z e y m
  have d : p (min u w) v (max u w) z := by
    rcases le_total u w with q|q
    · rwa [min_eq_left q,max_eq_right q]
    · rw [min_eq_right q,max_eq_left q]
      exact t _ _ _ _ (s _ _ _ _ (t _ _ _ _ m))
  have n : p (min u w) (min v z) (max u w) (max v z) := by
    rcases le_total v z with q|q
    · rwa [min_eq_left q,max_eq_right q]
    · rw [min_eq_right q,max_eq_left q]
      exact t _ _ _ _ (r _ _ _ _ (t _ _ _ _ d))
  apply h
  · rcases le_total (max u w) (min v z) with q|q
    · rw [min_eq_left q,max_eq_right q];exact t _ _ _ _ n
    · rw [min_eq_right q,max_eq_left q];exact n
  · exact le_min (min_le_max) (min_le_min e y)
  · exact min_le_max
  · exact max_le (max_le_max e y) (min_le_max)
end
end Explicit.Lattice.Rays
