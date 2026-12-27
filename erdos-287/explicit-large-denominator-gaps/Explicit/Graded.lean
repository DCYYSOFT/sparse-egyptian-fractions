import Explicit.FourGen
namespace Explicit.Lattice.Rays
noncomputable section
abbrev Point := ℤ × ℤ × ℤ × ℤ
def grade (x : Point) := x.1+2*x.2.1+3*x.2.2.1+4*x.2.2.2
theorem grade_sub (x v : Point) : grade (x-v) = grade x-grade v := by
  simp only [grade,Prod.fst_sub,Prod.snd_sub]
  ring

def space : Submodule ℝ (Point → ℝ) where
  carrier := {f | ∃ b : ℤ, ∀ x, grade x < b → f x = 0}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨b,u⟩ ⟨c,v⟩
    exact ⟨min b c,fun x h => by simp [u x (lt_min_iff.mp h).1,v x (lt_min_iff.mp h).2]⟩
  smul_mem' := by
    rintro a f ⟨b,u⟩
    exact ⟨b,fun x h => by simp [u x h]⟩

abbrev V := ↥space
abbrev EndV := Module.End ℝ V
def move (v : Point) : EndV where
  toFun f := ⟨fun x => f.val (x-v),by
    obtain ⟨b,h⟩ := f.property
    exact ⟨b+grade v,fun x t => h _ (by rw [grade_sub];omega)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem move_add (v w : Point) : move (v+w) = move v*move w := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change f.val (x-(v+w)) = f.val (x-v-w)
  rw [sub_add_eq_sub_sub]

abbrev Central := Subring.centralizer (Set.range move)
abbrev Op := ↥(Subring.center (↥Central))

def ray (v : Point) : Op :=
  ⟨⟨move v,Subring.mem_centralizer_iff.mpr (by
    rintro _ ⟨w,rfl⟩
    rw [← move_add,← move_add,add_comm])⟩,Subring.mem_center_iff.mpr (by
      intro g
      exact Subtype.ext (Subring.mem_centralizer_iff.mp g.property (move v) ⟨v,rfl⟩).symm)⟩

def act : Op →+* EndV := Central.subtype.comp (Subring.center (↥Central)).subtype
theorem act_inj : Function.Injective act := fun _ _ e => Subtype.ext (Subtype.ext e)
theorem ray_add (v w : Point) : ray (v+w) = ray v*ray w :=
  act_inj (move_add v w)
theorem ray_apply (v : Point) (f : V) (x : Point) :
    (act (ray v) f).val x = f.val (x-v) := rfl
end
end Explicit.Lattice.Rays
