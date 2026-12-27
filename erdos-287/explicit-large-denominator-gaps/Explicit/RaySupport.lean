import Explicit.Axes
namespace Explicit.Lattice.Rays
noncomputable section

def atom : V := ⟨fun x => if x = 0 then 1 else 0,0,by
  intro x h
  exact ite_eq_right (show x ≠ 0 by intro t;subst x;exact absurd h (by decide))⟩

def supported (u : Point →+ ℤ) (i : ℤ) (f : V) :=
  ∀ x, u x < i → f.val x = 0
def keeps (u : Point →+ ℤ) (P : Op) :=
  ∀ i f, supported u i f → supported u i (act P f)

variable {u : Point →+ ℤ} {v : Point} {P Q : Op}

theorem along_induction (p : 0 < grade v) (f : V) (x : Point)
    (h : ∀ n : ℕ, f.val (x-n • v) = 0) : (act (along v) f).val x = 0 := by
  obtain ⟨b,r⟩ := (act (along v) f).property
  have e (n : ℕ) (y : Point) (t : grade y < b+n) (w : ∀ k : ℕ, f.val (y-k • v) = 0) :
      (act (along v) f).val y = 0 := by
    induction n generalizing y with
    | zero => exact r y (by omega)
    | succ n ih =>
      rw [along_step p,show f.val y = 0 by simpa using w 0,zero_add]
      apply ih (y-v) (by rw [grade_sub];omega)
      intro k
      rw [sub_sub,← succ_nsmul']
      exact w _
  exact e (grade x-b+1).toNat x (by omega) h

theorem keeps.along (p : 0 < grade v) (h : 0 ≤ u v) : keeps u (Rays.along v) := by
  intro i f t x r
  apply along_induction p
  intro n
  apply t
  rw [map_sub,map_nsmul]
  exact (sub_le_self _ (nsmul_nonneg h n)).trans_lt r

theorem keeps.ray (h : 0 ≤ u v) : keeps u (Rays.ray v) := by
  intro i f t x r
  rw [ray_apply]
  exact t _ (by rw [map_sub];omega)

theorem keeps.mul (p : keeps u P) (q : keeps u Q) : keeps u (P*Q) := by
  intro i f t
  rw [map_mul,mul_apply_eq_comp]
  exact p i _ (q i _ t)

theorem keeps.sq (p : keeps u P) : keeps u (P^2) := by rw [pow_two];exact p.mul p
theorem keeps.neg (p : keeps u P) : keeps u (-P) := by
  intro i f t x r
  change -(act P f).val x = 0
  rw [p i f t x r,neg_zero]

theorem keeps.add (p : keeps u P) (q : keeps u Q) : keeps u (P+Q) := by
  intro i f t x r
  change (act P f).val x+(act Q f).val x = 0
  rw [p i f t x r,q i f t x r,zero_add]
end
end Explicit.Lattice.Rays
