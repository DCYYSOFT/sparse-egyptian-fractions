import Explicit.ShortChoice
import Explicit.CrossReduction
namespace Explicit.Design
open Geometry Real Products Mark Distribution
noncomputable section
variable {k H p M : ℕ} (D : Design k H p) (l : 1940400 ≤ log H)
variable (m : onset H ≤ M) {a b : Label k} (h : a ≠ b)
structure ShortMean (g : Mesh) : Prop where
  prime : ∀ w : ShortChoice,
    |D.pairAvg l m h (fun n => indicator D a n * w.test D (scale M) b n) -
      w.target| ≤ 4/10^14
  product : ∀ (w : ShortChoice) (o : Observable),
    |D.pairAvg l m h (fun n => o.original D (scale M) a n * w.test D (scale M) b n) -
      o.meshMain g (1000*H)*w.target| ≤ 4/10^14

variable {g : Mesh} (t : D.ShortMean l m h g) {j : Entry} (u : control j)
include t u
theorem square_prime :
    D.pairAvg l m h (D.squareAt (scale M) b (z j) (indicator D a)) ≤ 300000 := by
  let w : ShortChoice := ⟨j,u,true⟩
  have e : D.squareAt (scale M) b (z j) (indicator D a) =
      fun n => indicator D a n * w.test D (scale M) b n := by
    funext n
    simp only [squareAt,ShortChoice.test,ShortChoice.factor,ShortChoice.left,
      ShortChoice.right,w,ite_true,indicator]
    split <;> ring
  rw [e]
  linarith only [(abs_le.mp (t.prime w)).2,(abs_le.mp w.target_bound).2]

theorem square_values (i : Entry) :
    D.pairAvg l m h (D.squareAt (scale M) b (z j) (values D (scale M) a i)) ≤ 300000 := by
  let w : ShortChoice := ⟨j,u,true⟩
  let o := Observable.two i i
  have e : D.squareAt (scale M) b (z j) (values D (scale M) a i) =
      fun n => o.original D (scale M) a n * w.test D (scale M) b n := by
    funext n
    simp only [squareAt,ShortChoice.test,ShortChoice.factor,ShortChoice.left,
      ShortChoice.right,w,ite_true,Observable.original,Observable.eval,o,values]
    ring
  rw [e]
  have v : 0 < 1000*H := Nat.mul_pos (by decide) D.dim_pos
  have y : |o.meshMain g (1000*H)| ≤ 26 := by
    have u : |o.meshMain g (1000*H)-entry i i| ≤ 17/10^8 := Lattice.mesh_second g v i i
    linarith only [u,entry_bound i i,abs_sub_abs_le_abs_sub (o.meshMain g (1000*H)) (entry i i)]
  have r := mul_le_mul y w.target_bound (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at r
  linarith only [(abs_le.mp (t.product w o)).2,(abs_le.mp r).2]

theorem mixed_values (i : Entry) :
    |D.pairAvg l m h (fun n => values D (scale M) a i n * D.uncut (scale M) b j n) -
      main i * main j| ≤ 97/10^15 := by
  have v : 0 < 1000*H := Nat.mul_pos (by decide) D.dim_pos
  have e := Lattice.mesh_compare _ g v (Lattice.free_first v i)
  have f := mul_le_mul e (main_bound j) (abs_nonneg _) (by positivity)
  rw [← abs_mul,sub_mul] at f
  have r := t.product ⟨j,u,false⟩ (.one i)
  exact (abs_sub_le _ _ _).trans ((add_le_add r f).trans (by norm_num))
end
end Explicit.Design
