import Explicit.Sampled
namespace Explicit.Lattice
open Finset
noncomputable section
abbrev Stat := (d : ℕ) → (Fin d → ℕ) → ℝ
def expect (r : ℕ) (f : Stat) := ∑ d ∈ range (r+1), ordered d r (f d)/d.factorial
def delta (v : SeqR) : Stat := fun _ y =>
  ∑ S ∈ univ.powerset, (-1:ℝ)^S.card*v (∑ i ∈ S, y i)

theorem delta_geom (a : ℝ) (d : ℕ) (y : Fin d → ℕ) :
    delta (fun i => a^i) d y = ∏ i, (1-a^(y i)) := by
  simp only [delta,sub_eq_add_neg,prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_pow_eq_pow_sum,← prod_const,← prod_mul_distrib]
  simp

theorem delta_alt (j m : ℕ) (s : ℝ) (d : ℕ) (y : Fin d → ℕ) :
    delta (fun i => Mark.ramp j s (i/m)) d y =
      Mark.alt j s univ (coords m y) := by
  simp only [delta,Mark.alt,coords,Nat.cast_sum,sum_div]

namespace Sampled

theorem diff (d : ℕ) (y : Fin d → ℕ) : Sampled (fun x => delta x d y) :=
  sum _ (fun S x => (-1:ℝ)^S.card*x (∑ i ∈ S, y i))
    (fun _ _ => (coord _).scale _)

theorem order (d r : ℕ) (f : SeqR → (Fin d → ℕ) → ℝ)
    (h : ∀ y, Sampled (fun x => f x y)) : Sampled (fun x => ordered d r (f x)) := by
  induction d generalizing r with
  | zero =>
    by_cases e : r = 0
    · simpa only [ordered,e,ite_true] using h Fin.elim0
    · simp only [ordered,ite_eq_right e];exact zero
  | succ d ih =>
    simp only [ordered]
    refine sum _ (fun i x => ordered d (r-i) (fun y => f x (Fin.cons i y))/i) ?_
    exact fun i _ => (ih _ _ (fun y => h (Fin.cons i y))).divide _

theorem expectation (r : ℕ) (f : SeqR → Stat)
    (h : ∀ d y, Sampled (fun x => f x d y)) : Sampled (fun x => expect r (f x)) :=
  sum _ (fun d x => ordered d r (f x d)/d.factorial)
    (fun d _ => (order d r (fun x => f x d) (h d)).divide _)
end Sampled
end
end Explicit.Lattice
