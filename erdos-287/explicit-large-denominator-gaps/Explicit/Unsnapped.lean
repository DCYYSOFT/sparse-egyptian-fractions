import Explicit.RoughNorm
namespace Explicit.Lattice
open Real Finset Products Mark
noncomputable section
variable (o : Observable) (g : Mesh) {m j d : ℕ}
open scoped Classical in
def free (j m : ℕ) (y : Fin d → ℕ) :=
  if good m y then o.eval (fun i => testAt j i univ (coords m y)) else 0

theorem free_close (p : 0 < j) (e : d ≤ 2*10^70) (y : Fin d → ℕ) :
    |free o j m y-held o g j m y| ≤ exp (-(10:ℝ)^197) := by
  classical
  have b : ∀ i ∈ univ, 0 ≤ coords m y i := fun _ _ => div_nonneg (by positivity) (by positivity)
  have a : ((univ : Finset (Fin d)).card:ℝ) ≤ 2*10^70 := by
    rw [card_univ,Fintype.card_fin];exact_mod_cast e
  unfold free held
  split
  · cases o with
    | one i => exact (test_mesh g p b a i).trans (exp_le_exp.mpr (by norm_num))
    | two i k => exact pair_mesh g p b a i k
  · rw [sub_self,abs_zero]; exact (exp_pos _).le

def freeLayer (j m d : ℕ) := m*ordered d m (free o j m)/d.factorial

theorem free_layer_close (p : 0 < j) (h : 0 < m) (l : 2 ≤ d) (e : d ≤ 2*10^70) :
    |freeLayer o j m d - boxMass o g j m d| ≤ exp (-(10:ℝ)^196) := by
  classical
  cases d with
  | zero => omega
  | succ d =>
    rw [freeLayer,held_mass o g j h,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (d+1))).trans ?_
    refine (rough_norm h (exp_pos _).le d le_rfl _ _ (free_close o g p e)
      (fun y u => by simp [free,held,u])).trans ?_
    rw [← exp_log (by positivity : (0:ℝ) < ((10:ℝ)^70)^(d+1)),← exp_add,exp_le_exp,
      log_pow,log_pow]
    have y : ((d+1:ℕ):ℝ) ≤ 2*10^70 := by exact_mod_cast e
    have w := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10))
      (Nat.cast_nonneg (α := ℝ) (d+1))
    norm_num at w y ⊢
    linarith
end
end Explicit.Lattice
