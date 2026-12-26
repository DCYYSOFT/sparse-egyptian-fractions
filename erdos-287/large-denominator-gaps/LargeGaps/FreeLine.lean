import LargeGaps.MaskedBound
namespace LargeGaps.Lines
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N n p : ℕ} {L : Lines ι}

theorem free_sieve (hn : 1 < N) (np : 0 < n) (hp : p.Prime) (H : (ι → ℝ) → ℝ)
    (no : ∀ j, ¬p ∣ L.eval n j) :
    sieveSum (L.eval n) (dropPrime N p H) (Real.log N)⁻¹ =
      sieveSum (L.eval n) H (Real.log N)⁻¹ := by
  have pos (j : ι) : 0 < L.eval n j := Nat.add_pos_left (Nat.mul_pos (L.pos j) np) _
  apply sum_congr rfl
  intro d hd
  have dd := (mem_squareTuples pos).mp hd
  have dp (j : ι) := Nat.pos_of_dvd_of_pos (dd j).1 (pos j)
  rw [mask_eval hn p d dp]
  apply ite_eq_right
  intro e
  obtain ⟨j,_,hj⟩ := (hp.prime.dvd_finsetProd_iff _).mp e
  exact no j (hj.trans (dd j).1)

theorem free_control (hn : 1 < N) (np : 0 < n) (hp : p.Prime) (H : (ι → ℝ) → ℝ) :
    sieveSum (L.eval n) (dropPrime N p H) (Real.log N)⁻¹ ^ 2 * L.freeFlag p n ≤
      sieveSum (L.eval n) H (Real.log N)⁻¹ ^ 2 := by
  by_cases no : ∀ j, ¬p ∣ L.eval n j
  · rw [free_sieve hn np hp H no]
    simp [freeFlag,rootFlag,no]
  push Not at no
  obtain ⟨j,hj⟩ := no
  have t : L.freeFlag p n ≤ 0 := by
    rw [freeFlag,sub_nonpos]
    have h : L.rootFlag p j n = 1 := ite_eq_left hj
    rw [← h]
    exact single_le_sum (f := fun i => L.rootFlag p i n) (fun i _ => by unfold rootFlag; split <;> norm_num) (mem_univ j)
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) t).trans (sq_nonneg _)
end
end LargeGaps.Lines
