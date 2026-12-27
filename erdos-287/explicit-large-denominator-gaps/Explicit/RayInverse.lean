import Explicit.Graded
namespace Explicit.Lattice.Rays
noncomputable section
variable {v : Point}
def diff (v : Point) : EndV := 1-move v

theorem diff_apply (v : Point) (f : V) (x : Point) :
    (diff v f).val x = f.val x-f.val (x-v) := rfl

theorem diff_inj (p : 0 < grade v) : Function.Injective (diff v) := by
  intro f g h
  obtain ⟨b,u⟩ := f.property
  obtain ⟨c,w⟩ := g.property
  have e (n : ℕ) (x : Point) (t : grade x < min b c+n) : f.val x = g.val x := by
    induction n generalizing x with
    | zero => rw [u x (by omega),w x (by omega)]
    | succ n ih =>
      have z := congrArg (fun y : V => y.val x) h
      change f.val x-f.val (x-v) = g.val x-g.val (x-v) at z
      rw [ih (x-v) (by rw [grade_sub];omega)] at z
      exact sub_left_injective z
  exact Subtype.ext (funext fun x => e (grade x-min b c+1).toNat x (by omega))

def walk (v : Point) (f : V) : ℕ → Point → ℝ
  | 0,_ => 0
  | n+1,x => f.val x+walk v f n (x-v)

theorem diff_surj (p : 0 < grade v) : Function.Surjective (diff v) := by
  intro f
  obtain ⟨b,u⟩ := f.property
  have h (n : ℕ) (x : Point) (t : grade x < b) : walk v f n x = 0 := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [walk,u _ t,ih (x-v) (by rw [grade_sub];omega),add_zero]
  have e (n m : ℕ) (x : Point) (a : grade x < b+n) (c : grade x < b+m) :
      walk v f n x = walk v f m x := by
    induction n generalizing m x with
    | zero => rw [h _ _ (by omega),h _ _ (by omega)]
    | succ n ih =>
      cases m with
      | zero => rw [h _ _ (by omega),h _ _ (by omega)]
      | succ m => rw [walk,walk,ih m (x-v) (by rw [grade_sub];omega) (by rw [grade_sub];omega)]
  let n (x : Point) := (grade x-b+1).toNat
  refine ⟨⟨fun x => walk v f (n x) x, b,fun x t => h _ x t⟩,Subtype.ext ?_⟩
  funext x
  change walk v f (n x) x-walk v f (n (x-v)) (x-v) = f.val x
  rw [e (n x) (n x+1) x (by unfold n;omega)
    (by unfold n;omega),walk,e (n x) (n (x-v)) (x-v) (by unfold n;rw [grade_sub];omega)
      (by unfold n;omega),add_sub_cancel_right]
end
end Explicit.Lattice.Rays
