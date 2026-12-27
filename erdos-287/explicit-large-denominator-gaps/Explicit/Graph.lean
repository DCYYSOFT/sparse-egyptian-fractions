import Explicit.Statement
namespace Explicit
open Finset
abbrev Vertex := Fin 26

def linked (x y : Vertex) : Prop :=
  (y-x).val ∈ ([7,8,10,12,14,16,18,19] : List ℕ)

def independent (S : Finset Vertex) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ linked x y

def color (d x : Vertex) : Fin 6 :=
  if x = 0 then 0 else if x = d then 1 else
  if d = 9 then
    if x.val ∈ [3,15,22] then 2 else if x.val ∈ [4,11] then 3 else
    if x.val ∈ [5,24] then 4 else 5
  else if d = 11 then
    if x.val ∈ [2,9] then 2 else if x.val ∈ [5,17,24] then 3 else
    if x.val ∈ [6,13,20] then 4 else 5
  else
    if x.val ∈ [2,9] then 2 else if x.val ∈ [4,11] then 3 else
    if x.val ∈ [15,22] then 4 else 5

def far (d : Vertex) : Prop := d = 9 ∨ d = 11 ∨ d = 13
instance (x y : Vertex) : Decidable (linked x y) := by unfold linked; infer_instance
instance (d : Vertex) : Decidable (far d) := by unfold far; infer_instance

def colored (d : Vertex) := ∀ x : Vertex, ¬linked 0 x → ¬linked d x →
  ∀ y : Vertex, ¬linked 0 y → ¬linked d y → ¬linked x y → color d x = color d y → x = y

set_option maxHeartbeats 800000 in
theorem color_valid {d : Vertex} (h : far d) : colored d := by
  rcases h with rfl|rfl|rfl <;> unfold colored <;> decide +kernel

theorem far_bound {S : Finset Vertex} (a : independent S) {x y : Vertex}
    (hx : x ∈ S) (hy : y ∈ S) (d : far (y-x)) : S.card ≤ 6 := by
  let f := fun z => color (y-x) (z-x)
  have h : Set.InjOn f S := by
    intro i hi j hj eq
    have l (u v : Vertex) (p : u ∈ S) (q : v ∈ S) : ¬linked (u-x) (v-x) := by
      simpa only [linked,sub_sub_sub_cancel_right] using a u p v q
    have g (u : Vertex) (p : u ∈ S) : ¬linked 0 (u-x) := by simpa using l x u hx p
    exact sub_left_inj.mp ((color_valid d) (i-x) (g i hi) (l y i hy hi)
      (j-x) (g j hj) (l y j hy hj) (l i j hi hj) eq)
  simpa using card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) h
end Explicit
