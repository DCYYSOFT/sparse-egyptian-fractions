import Explicit.BinaryForm
namespace Explicit.Lattice.Rays.Form
noncomputable section
variable {R : Type*} [CommRing R] {f : R → R → R} {n : ℕ}

theorem peel (t : Form (n+1) f) {a : R} (e : f a 1 = 0)
    (h : ∀ g, Form n g → (∀ b, IsUnit (b-a) → f b 1 = 0 → g b 1 = 0) →
      ∀ x y, g x y = 0) : ∀ x y, f x y = 0 := by
  rw [Form] at t
  obtain ⟨g,p,q⟩ := t a
  have v := h g p (by
    intro b u z
    rw [q,e,zero_mul,zero_add,mul_one] at z
    exact u.mul_left_cancel (z.trans (mul_zero _).symm))
  intro x y
  rw [q,e,v,zero_mul,mul_zero,add_zero]

theorem five (t : Form 4 f) {a b c d e : R}
    (ab : IsUnit (b-a)) (ac : IsUnit (c-a)) (ad : IsUnit (d-a)) (ae : IsUnit (e-a))
    (bc : IsUnit (c-b)) (bd : IsUnit (d-b)) (be : IsUnit (e-b))
    (cd : IsUnit (d-c)) (ce : IsUnit (e-c)) (de : IsUnit (e-d))
    (p : f a 1 = 0) (q : f b 1 = 0) (r : f c 1 = 0) (s : f d 1 = 0) (u : f e 1 = 0) :
    ∀ x y, f x y = 0 := by
  refine peel t p fun g v i => ?_
  refine peel v (i b ab q) fun k w j => ?_
  refine peel w (j c bc (i c ac r)) fun l z m => ?_
  refine peel z (m d cd (j d bd (i d ad s))) fun o y h => ?_
  have x := h e de (m e ce (j e be (i e ae u)))
  rw [Form] at y
  exact fun a b => (y a b).trans ((y e 1).symm.trans x)

def block (a b c d x y : R) := (x-a*y)*((x-b*y)*((x-c*y)*(x-d*y)))

theorem block_form (a b c d : R) : Form 4 (block a b c d) := by
  have h : Form 0 (fun _ _ : R => 1) := by rw [Form];intros;rfl
  unfold block; simpa only [mul_one] using! ((((h.line d).line c).line b).line a)
end
end Explicit.Lattice.Rays.Form
