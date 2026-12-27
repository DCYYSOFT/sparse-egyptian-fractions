import Explicit.Partition
namespace Explicit.Lattice
open Finset
noncomputable section
def pair (r : ℕ) (v w : SeqR) := expect r (fun d y => delta v d y*delta w d y)
def energy (r : ℕ) (v w : SeqR) := ∑ i ∈ range r, (v i-v (i+1))*(w i-w (i+1))

theorem pair_comm (r : ℕ) (v w : SeqR) : pair r v w = pair r w v := by
  unfold pair
  simp only [mul_comm]

theorem energy_comm (r : ℕ) (v w : SeqR) : energy r v w = energy r w v :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_sample (r : ℕ) (v : SeqR) : Sampled (pair r v) :=
  Sampled.expectation r (fun x d y => delta v d y*delta x d y)
    (fun d y => (Sampled.diff d y).scale _)

theorem energy_sample (r : ℕ) (v : SeqR) : Sampled (energy r v) :=
  Sampled.sum (range r) (fun i x => (v i-v (i+1))*(x i-x (i+1)))
    (fun i _ => ((Sampled.coord i).sub (Sampled.coord (i+1))).scale _)

theorem geom_pair (a b : ℝ) (r : ℕ) :
    pair (r+1) (fun i => a^i) (fun i => b^i) = energy (r+1) (fun i => a^i) (fun i => b^i) := by
  unfold pair expect energy
  simp_rw [delta_geom,← prod_mul_distrib]
  exact pair_cycle a b r

theorem pair_identity {r : ℕ} (h : 0 < r) (v w : SeqR) : pair r v w = energy r v w := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  refine (pair_sample _ _).ext (energy_sample _ _) (fun a => ?_) w
  rw [pair_comm,energy_comm]
  exact (pair_sample _ _).ext (energy_sample _ _) (fun b => geom_pair a b n) v
end
end Explicit.Lattice
