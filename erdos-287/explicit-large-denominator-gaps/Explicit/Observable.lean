import Explicit.BoxExact
namespace Explicit.Mark
open Products Real Geometry
noncomputable section
set_option maxRecDepth 8192
inductive Observable
  | one (i : Entry)
  | two (i k : Entry)
namespace Observable

def eval : Observable → (Entry → ℝ) → ℝ
  | one i, f => f i
  | two i k, f => f i*f k

variable (o : Observable) (g : Mesh) {j d N n : ℕ}

theorem zero : o.eval (fun _ => 0) = 0 := by cases o <;> simp [eval]

theorem size {f : Entry → ℝ} (e : ∀ i, |f i| ≤ exp (10^73)) :
    |o.eval f| ≤ exp (10^74) := by
  cases o with
  | one i => exact (e i).trans (exp_le_exp.mpr (by norm_num))
  | two i k =>
    rw [eval,abs_mul]
    refine (mul_le_mul (e i) (e k) (abs_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    norm_num

theorem cell_size (p : 0 < j) (e : d ≤ 2*10^70) (x : Fin d → g.cells) :
    |boxValue g j o.eval x| ≤ exp (10^74) := by
  apply o.size
  intro i
  apply test_size p
  · intro k _
    exact div_nonneg (Nat.cast_nonneg _) g.dp.le
  · rw [Finset.card_univ,Fintype.card_fin]
    exact_mod_cast e

theorem mesh_error (p : 0 < j) (a : 0 < n) (r : rough N n)
    (w : (n.primeFactors.card:ℝ) ≤ 2*10^70) :
    |o.eval (U j N n)-snapped g j o.eval N n| ≤ exp (-(10:ℝ)^197) := by
  have t : U j N n = fun i => testAt j i n.primeFactors (coord N) :=
    funext fun i => (test_actual a r _ _).symm
  have b : ∀ q ∈ n.primeFactors, 0 ≤ coord N q := fun q _ =>
    div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  rw [t]
  cases o with
  | one i => exact (test_mesh g p b w i).trans (exp_le_exp.mpr (by norm_num))
  | two i k => exact pair_mesh g p b w i k

theorem total_size (v : 0 < log N) (p : 0 < j) (n : ℕ) :
    |boxTotal g j o.eval N n| ≤ exp (10^75) := by
  refine (total_bound g j o.eval v (exp_pos _).le (fun _ => o.cell_size g p) n).trans ?_
  have z : 2*10^70 ≤ exp ((10:ℝ)^74) := by linarith [add_one_le_exp ((10:ℝ)^74)]
  refine (mul_le_mul_of_nonneg_right z (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  norm_num
end Observable
end
end Explicit.Mark
