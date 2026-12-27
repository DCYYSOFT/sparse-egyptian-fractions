import Explicit.Translate
namespace Explicit.Lattice.Rays
open PowerSeries
noncomputable section
abbrev Family := ℕ → Test
def seed : Family
  | 0 => fun x y z w => x 0*y 0*z 0*w 0
  | _+1 => 0
def cut (v : Point) (F : Family) : Family
  | 0 => F 0
  | r+1 => F (r+1)-translate v (F r)
def grow (v : Point) (F : Family) : Family
  | 0 => F 0
  | r+1 => F (r+1)+translate v (grow v F r)
def sound (F : Family) := ∀ r, Multi (F r)
def view (F : Family) (x y z w : ℝ) := PowerSeries.mk (fun r => probe (F r) x y z w)
variable {F : Family}

theorem sound_seed : sound seed := by
  intro r
  cases r with
  | zero =>
    rw [seed]
    exact ⟨fun _ _ _ => (((Sampled.coord 0).right _).right _).right _,
      fun _ _ _ => (((Sampled.coord 0).scale _).right _).right _,
      fun _ _ _ => ((Sampled.coord 0).scale _).right _,
      fun _ _ _ => (Sampled.coord 0).scale _⟩
  | succ r =>
    rw [seed]
    exact ⟨fun _ _ _ => Sampled.zero,fun _ _ _ => Sampled.zero,
      fun _ _ _ => Sampled.zero,fun _ _ _ => Sampled.zero⟩

theorem sound.cut (p : sound F) (v : Point) : sound (Rays.cut v F) := by
  rintro (_|r)
  · exact p 0
  · rw [Rays.cut];exact (p _).sub ((p _).translate v)

theorem sound.grow (p : sound F) (v : Point) : sound (Rays.grow v F) := by
  intro r
  induction r with
  | zero => exact p 0
  | succ r ih => rw [Rays.grow];exact (p _).add (ih.translate v)

theorem view_seed (x y z w : ℝ) : view seed x y z w = 1 := by
  apply PowerSeries.ext
  intro r
  rw [view,coeff_mk,coeff_one]
  cases r <;> simp [probe,seed,exponential]

theorem view_cut (p : sound F) (v : Point) (x y z w : ℝ) :
    view (cut v F) x y z w = lin (weight v x y z w)*view F x y z w := by
  apply PowerSeries.ext
  intro r
  rw [lin,sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,view,coeff_mk]
  cases r with
  | zero => rw [cut,coeff_zero_X_mul,mul_zero,sub_zero,view,coeff_mk]
  | succ r =>
    rw [cut,coeff_succ_X_mul,view,coeff_mk,coeff_mk,← probe_translate (p r)]
    rfl

theorem view_grow (p : sound F) (v : Point) (x y z w : ℝ) :
    view (grow v F) x y z w = geo (weight v x y z w)*view F x y z w := by
  have h : cut v (grow v F) = F := by
    funext r
    cases r with
    | zero => rfl
    | succ r => rw [cut,grow,add_sub_cancel_right]
  have e := view_cut (p.grow v) v x y z w
  rw [h] at e
  rw [e,← mul_assoc,mul_comm (geo _),geo_lin,one_mul]
end
end Explicit.Lattice.Rays
