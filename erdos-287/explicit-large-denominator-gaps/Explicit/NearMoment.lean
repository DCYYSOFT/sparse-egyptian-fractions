import Explicit.Packet
namespace Explicit.Lattice.Rays
open Mark
noncomputable section

def room (m r : ℕ) (x y z w : ℝ) := (x+y+z+w+12*eps)*m ≤ 2*r
def model := density (1/96)
variable {m r : ℕ} {i j k l : ℤ} {x y z w : ℝ}

theorem near_moment (q : Fine m) (h : room m r x y z w)
    (a : node m x i) (b : node m y j) (c : node m z k) (d : node m w l) :
    |moment r i j k l/(m:ℝ)^3-density (phase (i+j+k+l)) x y z w| ≤ 72*eps := by
  unfold room at h
  have e : i+j+k+l ≤ 2*(r:ℤ) := by
    exact_mod_cast (show (i:ℝ)+j+k+l ≤ 2*r by
      linarith only [a.size q,b.size q,c.size q,d.size q,h])
  have u := scaled_moment q.pos (a.upper q) (b.upper q) (c.upper q) (d.upper q) e
  obtain ⟨p,v⟩ := phase_range (i+j+k+l)
  have f := (density_lip p v a b c d).gap
  have t : (1:ℝ) ≤ m := by exact_mod_cast q.pos
  have g : 3/(m:ℝ)^2 ≤ 3*eps := by
    have y := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ (m:ℝ)^2 by nlinarith) eps_pos.le
    rw [div_le_iff₀ (by positivity)]
    linarith only [q.fine,y]
  exact (abs_sub_le _ _ _).trans ((add_le_add u f).trans (by linarith only [g]))

def twin (i : ℤ) : SeqR := fun t => (knot i t+knot (i-1) t)/2
theorem sampled_twin {F : SeqR → ℝ} (p : Sampled F) (i : ℤ) :
    F (twin i) = (F (knot i)+F (knot (i-1)))/2 := by
  obtain ⟨S,c,h⟩ := p
  rw [h,h,h,← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun t _ => by unfold twin;ring

theorem one_twin (q : Fine m) (h : room m r x y z w)
    (a : node m x i ∧ node m x (i-1)) (b : node m y j) (c : node m z k) (d : node m w l) :
    |quad r (twin i) (knot j) (knot k) (knot l)/(m:ℝ)^3-model x y z w| ≤ 72*eps := by
  have u := near_moment q h a.1 b c d
  have v := near_moment q h a.2 b c d
  rw [show i-1+j+k+l = i+j+k+l-1 by omega] at v
  unfold moment at u v
  rw [sampled_twin ((multi_quad r).1 _ _ _),model,← phase_mean (i+j+k+l),div_right_comm,add_div _ _ ((m:ℝ)^3),abs_le]
  constructor <;> linarith only [abs_le.mp u,abs_le.mp v]
end
end Explicit.Lattice.Rays
