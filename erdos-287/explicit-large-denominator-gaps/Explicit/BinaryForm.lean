import Explicit.RaySum
namespace Explicit.Lattice.Rays
noncomputable section
variable {R : Type*} [CommRing R]
def Form : ℕ → (R → R → R) → Prop
  | 0,f => ∀ x y, f x y = f 0 0
  | n+1,f => ∀ a, ∃ g, Form n g ∧ ∀ x y, f x y = f a 1*y^(n+1)+(x-a*y)*g x y

namespace Form
variable {f g : R → R → R} {n : ℕ}
theorem add (u : Form n f) (v : Form n g) : Form n (fun x y => f x y+g x y) := by
  induction n generalizing f g with
  | zero =>
    rw [Form] at *
    exact fun x y => congrArg₂ (· + ·) (u x y) (v x y)
  | succ n ih =>
    rw [Form] at *
    intro a
    obtain ⟨l,p,h⟩ := u a
    obtain ⟨r,q,e⟩ := v a
    exact ⟨_,ih p q,fun x y => by rw [h x y,e x y];ring⟩

theorem scale (u : Form n f) (b : R) : Form n (fun x y => b*f x y) := by
  induction n generalizing f with
  | zero =>
    rw [Form] at *
    exact fun x y => by rw [u x y]
  | succ n ih =>
    rw [Form] at *
    intro a
    obtain ⟨l,p,h⟩ := u a
    exact ⟨_,ih p,fun x y => by rw [h x y];ring⟩

theorem step (u : Form n f) (b c : R) : Form (n+1) (fun x y => (b*x+c*y)*f x y) := by
  induction n generalizing f b c with
  | zero =>
    rw [Form] at u
    change Form (Nat.succ 0) (fun x y => (b*x+c*y)*f x y)
    rw [Form]
    intro a
    refine ⟨fun _ _ => b*f 0 0,by rw [Form];intros;rfl,fun x y => ?_⟩
    rw [u x y,u a 1]
    ring
  | succ n ih =>
    rw [Form] at u ⊢
    intro a
    obtain ⟨l,p,h⟩ := u a
    have t : Form (n+1) f := by rw [Form];exact u
    refine ⟨_,(t.scale b).add (ih p 0 (b*a+c)),fun x y => ?_⟩
    rw [h x y]
    ring

theorem line (u : Form n f) (b : R) : Form (n+1) (fun x y => (x-b*y)*f x y) := by
  simpa only [one_mul,neg_mul,← sub_eq_add_neg] using u.step 1 (-b)
end Form
end
end Explicit.Lattice.Rays
