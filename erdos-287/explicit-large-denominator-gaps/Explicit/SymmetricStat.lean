import Explicit.ShiftEnergy
namespace Explicit.Lattice
open Real Finset
noncomputable section
variable {d : ℕ}

def symmFn (f : (Fin d → ℕ) → ℝ) : Prop :=
  ∀ x y, (∀ u : SeqR, (∏ i, u (x i)) = ∏ i, u (y i)) → f x = f y
def symmetric (f : Stat) : Prop := ∀ d, symmFn (f d)
def prepend (k : ℕ) (f : Stat) : Stat := fun d y => f (d+1) (Fin.cons k y)
def tally (u : SeqR) : Stat := fun _ y => ∑ i, u (y i)

theorem symm_tail {f : (Fin (d+1) → ℕ) → ℝ} (e : symmFn f) (k : ℕ) :
    symmFn (fun y : Fin d → ℕ => f (Fin.cons k y)) := by
  intro x y t
  apply e
  intro u
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,t u]

theorem symm_exchange {f : (Fin (d+2) → ℕ) → ℝ} (e : symmFn f) (i j : ℕ)
    (y : Fin d → ℕ) : f (Fin.cons i (Fin.cons j y)) = f (Fin.cons j (Fin.cons i y)) := by
  apply e
  intro u
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [mul_left_comm]

theorem symm_delta (v : SeqR) : symmetric (delta v) := by
  intro d x y h
  exact (Sampled.diff d x).ext (Sampled.diff d y) (fun a => by
    rw [delta_geom,delta_geom]
    exact h (fun i => 1-a^i)) v

theorem delta_cons (v : SeqR) (k : ℕ) (y : Fin d → ℕ) :
    delta v (d+1) (Fin.cons k y) = delta (stepDiff k v) d y := by
  have h : Sampled (fun z => delta (stepDiff k z) d y) :=
    Sampled.sum _ (fun S z => (-1:ℝ)^S.card*stepDiff k z (∑ i ∈ S,y i))
      fun _ _ => ((Sampled.coord _).sub (Sampled.coord _)).scale _
  refine (Sampled.diff _ _).ext h (fun a => ?_) v
  rw [delta_geom,Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [← delta_geom,delta,delta,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [stepDiff,pow_add]
  ring

theorem tally_cons (u : SeqR) (k : ℕ) (y : Fin d → ℕ) :
    tally u (d+1) (Fin.cons k y) = u k + tally u d y := by
  simp only [tally,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
end
end Explicit.Lattice
