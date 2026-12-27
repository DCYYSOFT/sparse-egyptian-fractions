import Explicit.DoubleMain
namespace Explicit.Lattice.Rays
open Real Finset Mark
noncomputable section
variable {i k : Entry} {m n j : ℕ}

def combined (i : Entry) (j m n : ℕ) (x y : SeqR) :=
  m*quad (m-n) (soft j m (s i)) (soft j m (z i)) x y
def shifted (i k : Entry) (j m n : ℕ) :=
  combined i j m n (stepDiff n (soft j m (s k))) (stepDiff n (soft j m (z k)))

theorem single_select (q : Fine m) (a : 5 ≤ i.val) (b : k.val < 5) (j : ℕ) :
    mean i k j m = weighted m i (shifted i k j m) := by
  have h : joint i k j m = counted m i (rawFour i k j m) := by
    funext d y
    rw [joint_eq,mark_tally a,Mark.multiplicity,ite_eq_left b,one_mul];rfl
  have t : symmetric (rawFour i k j m) := symm_fourth _ _ _ _
  rw [mean,h,select_band q a (by omega) t,mul_sum,weighted]
  refine sum_congr rfl fun n u => ?_
  have e : prepend n (rawFour i k j m) =
      fourth (soft j m (s i)) (soft j m (z i)) (stepDiff n (soft j m (s k)))
        (stepDiff n (soft j m (z k))) := by
    funext d y
    simp only [prepend,rawFour,fourth,delta_cons,
      skip_soft q a u (radius_s i) (mark_support a).2.1,
      skip_soft q a u (radius_z i) ((Mark.supported i).2.1.trans_lt (mark_support a).2.1)]
  rw [e,← mul_div_assoc]
  rfl

def piece (i k : Entry) (x y : ℝ) :=
  inverse4 (s i) (z i) (s k) (z k)*model (s i) (z i) (s k-x) (z k-y)
def mixed (i k : Entry) (t : ℝ) :=
  (piece i k 0 0-piece i k t 0)-(piece i k 0 t-piece i k t t)

theorem piece_bound (v : 0 < j) (q : Fine m) (a : 5 ≤ i.val) (p : n ∈ band m i)
    (k : Entry) (x y : ℕ) (h : x ≤ m) (l : y ≤ m) :
    |combined i j m n (forward x (soft j m (s k))) (forward y (soft j m (z k)))-
      piece i k (x/m) (y/m)| ≤ 4/10^12 := by
  have e (x : ℝ) (u : Radius x) : (plain m u).f j = soft j m x := by
    funext n; simp [plain,Term.f,forward]
  have t := one_room q a p k
  have g := smooth_main v q (plain m (radius_s i)) (plain m (radius_z i))
    (moved (radius_s k) h) (moved (radius_z k) l) (r := m-n) (by
      rw [plain_x,plain_x]
      unfold room at t ⊢
      apply le_trans _ t
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      simp only [Term.x,moved]
      linarith [show 0 ≤ (x:ℝ)/m by positivity,show 0 ≤ (y:ℝ)/m by positivity])
  simp only [e,predicted,plain_x] at g
  exact g
end
end Explicit.Lattice.Rays
