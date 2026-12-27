import Explicit.PairTotal
import Explicit.PairBridge
namespace Explicit.Design
open Real Geometry Products Finset Mark Distribution
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b) (g : Mesh)

include D in
theorem mesh_cap (o : Observable) : |o.meshMain g (1000*H)| ≤ 26 := by
  have v : 0 < 1000*H := Nat.mul_pos (by decide) D.dim_pos
  cases o with
  | one i =>
    have r := Lattice.mesh_first g v i
    linarith only [r,main_bound i,abs_sub_abs_le_abs_sub
      ((Observable.one i).meshMain g (1000*H)) (main i)]
  | two i j =>
    have r := Lattice.mesh_second g v i j
    linarith only [r,entry_bound i j,abs_sub_abs_le_abs_sub
      ((Observable.two i j).meshMain g (1000*H)) (entry i j)]

theorem short_transfer
    (aux : ∀ (j : Entry) (x : ℝ), x = s j ∨ x = z j →
      D.pairAvg l m h (D.majorSquare (scale M) a b x) ≤ 10^80)
    (mean : ∀ w : ShortChoice, ∃ C : ℝ, |C-w.target| ≤ 1/10^15 ∧
      |D.pairAvg l m h (fun n => indicator D a n * w.test D (scale M) b n)-C| ≤ 1/10^15 ∧
      D.Rectangles l m h w g C) :
    D.ShortMean l m h g := by
  constructor
  · intro w
    obtain ⟨C,e,f,_⟩ := mean w
    exact (abs_sub_le _ _ _).trans ((add_le_add f e).trans (by norm_num))
  intro w o
  obtain ⟨C,e,f,r⟩ := mean w
  have v := D.pair_grid l m h w o g (aux w.j w.left (by
    unfold ShortChoice.left
    split <;> simp)) (aux w.j w.right (Or.inr rfl))
  have t := D.pair_approx l m h w g o r f
  have u := mul_le_mul (D.mesh_cap g o) e (abs_nonneg _) (by norm_num)
  rw [← abs_mul,mul_sub] at u
  exact (abs_sub_le _ _ _).trans ((add_le_add v
    ((abs_sub_le _ _ _).trans (add_le_add t u))).trans (by norm_num))
end
end Explicit.Design
