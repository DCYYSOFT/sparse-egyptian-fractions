import Explicit.NearMoment
namespace Explicit.Lattice.Rays
open Mark
noncomputable section
variable {m r : ℕ} {i j k l : ℤ} {x y z w : ℝ}

def scaled (m r : ℕ) : Test := fun a b c d => quad r a b c d/(m:ℝ)^3
theorem multi_scaled (m r : ℕ) : Multi (scaled m r) :=
  ⟨fun _ _ _ => ((multi_quad r).1 _ _ _).divide _,fun _ _ _ => ((multi_quad r).2.1 _ _ _).divide _,
    fun _ _ _ => ((multi_quad r).2.2.1 _ _ _).divide _,fun _ _ _ => ((multi_quad r).2.2.2 _ _ _).divide _⟩

theorem twin_avg {F : SeqR → ℝ} (h : Sampled F) {a b : ℝ}
    (u : node m x i ∧ node m x (i-1))
    (v : ∀ t, node m x t → |F (knot t)-a| ≤ b) :
    |F (twin i)-a| ≤ b := by
  rw [sampled_twin h,abs_le]
  constructor <;> linarith only [abs_le.mp (v _ u.1),abs_le.mp (v _ u.2)]

theorem four_twins (q : Fine m) (h : room m r x y z w)
    (a : node m x i ∧ node m x (i-1)) (b : node m y j ∧ node m y (j-1))
    (c : node m z k ∧ node m z (k-1)) (d : node m w l ∧ node m w (l-1)) :
    |scaled m r (twin i) (twin j) (twin k) (twin l)-model x y z w| ≤ 72*eps := by
  have t := multi_scaled m r
  refine twin_avg (t.2.2.2 _ _ _) d fun l' d' => ?_
  refine twin_avg (t.2.2.1 _ _ _) c fun k' c' => ?_
  exact twin_avg (t.2.1 _ _ _) b fun _ b' => one_twin q h a b' c' d'
end
end Explicit.Lattice.Rays
