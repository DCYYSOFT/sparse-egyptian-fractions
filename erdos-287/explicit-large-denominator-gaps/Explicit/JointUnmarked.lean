import Explicit.JointBridge
namespace Explicit.Lattice.Rays
open Mark Finset
noncomputable section
variable {i k : Entry} {j m r : ℕ}

def rawFour (i k : Entry) (j m : ℕ) := fourth (soft j m (s i)) (soft j m (z i))
  (soft j m (s k)) (soft j m (z k))
def plainValue (i k : Entry) := inverse4 (s i) (z i) (s k) (z k)*model (s i) (z i) (s k) (z k)
def singleMass (i k : Entry) (j m r : ℕ) := m*expect r (rawFour i k j m)

theorem single_approx (v : 0 < j) (q : Fine m) (h : room m r (s i) (z i) (s k) (z k)) :
    |singleMass i k j m r-plainValue i k| ≤ 4/10^12 := by
  have e (x : ℝ) (u : Radius x) : (plain m u).f j = soft j m x := by
    funext n; simp [plain,Term.f,forward]
  have t := smooth_main v q (plain m (radius_s i)) (plain m (radius_z i))
    (plain m (radius_s k)) (plain m (radius_z k)) (r := r) (by simp only [plain_x];exact h)
  simp only [e,predicted,plain_x] at t
  exact t

theorem full_room (i k : Entry) (m : ℕ) : room m m (s i) (z i) (s k) (z k) := by
  have u : s i+z i+s k+z k+12*eps ≤ 2 := by
    unfold eps
    linarith [upper_s i,upper_s k,(Mark.supported i).2.1,(Mark.supported k).2.1]
  exact mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)

theorem joint_eq (i k : Entry) (j m d : ℕ) (y : Fin d → ℕ) :
    joint i k j m d y = Mark.multiplicity i univ (coords m y)*
      (Mark.multiplicity k univ (coords m y)*rawFour i k j m d y) := by
  unfold joint row rawFour fourth
  ring

theorem mean_unmarked (v : 0 < j) (q : Fine m) (a : i.val < 5) (b : k.val < 5) :
    |mean i k j m-plainValue i k| ≤ 4/10^12 := by
  have h : joint i k j m = rawFour i k j m := by
    funext d y
    simp only [joint_eq,Mark.multiplicity,ite_eq_left a,ite_eq_left b,one_mul]
  rw [mean,h]
  exact single_approx v q (full_room i k m)

theorem mean_comm (i k : Entry) (j m : ℕ) : mean i k j m = mean k i j m := by
  have h : joint i k j m = joint k i j m := by funext d y;exact mul_comm _ _
  rw [mean,h];rfl
end
end Explicit.Lattice.Rays
