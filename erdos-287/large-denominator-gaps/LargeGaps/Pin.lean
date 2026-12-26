import LargeGaps.SieveSplit
namespace LargeGaps
open Finset
noncomputable section
variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

theorem pin_sieve (e : ι ⊕ κ ≃ η) (F : η → ℕ) {N : ℕ} (hn : 1 < N)
    {u : ℝ} (hu : 0 < u) (hp : ∀ i, 0 < F i) (rough : ∀ j, Rough N u (onSet e F j))
    (H : (η → ℝ) → ℝ) (G : (ι → ℝ) → ℝ)
    (cut : ∀ r, H r ≠ 0 → ∀ i, r i ≤ u)
    (zero : ∀ r, (∀ j, r (e (.inr j)) = 0) → H r = G (fun i => r (e (.inl i)))) :
    sieveSum F H (Real.log N)⁻¹ = sieveSum (off e F) G (Real.log N)⁻¹ := by
  let v : ℝ → ℝ := fun t => if t ≤ u then 1 else 0
  have h1 (j : κ) : sieveValue N (onSet e F j) v = 1 :=
    sieve_one hn (hp _) (rough j) v (ite_eq_left hu.le) (fun _ h => ite_eq_right (not_le.mpr h))
  rw [sieve_split e F N H G v,prod_eq_one (fun j _ => h1 j),mul_one]
  intro d hd
  let r := fun i => Real.log (d i)/Real.log N
  by_cases h : ∀ j, r (e (.inr j)) ≤ u
  · have z (j : κ) : r (e (.inr j)) = 0 := by
      have dvd := ((mem_squareTuples hp).mp hd (e (.inr j))).1
      have a := rough_divisor (hp _) (rough j) dvd (log_cut hn
        (Nat.pos_of_dvd_of_pos dvd (hp _)) (h j))
      simp [r,a]
    have k (j : κ) : v (Real.log (onSet e d j)/Real.log N) = 1 := ite_eq_left (h j)
    rw [prod_eq_one (fun j _ => k j),mul_one]
    exact zero r z
  · push Not at h
    obtain ⟨j,hj⟩ := h
    have a : H r = 0 := Classical.byContradiction fun b => (not_le.mpr hj) (cut r b _)
    have b : v (Real.log (onSet e d j)/Real.log N) = 0 := ite_eq_right (not_le.mpr hj)
    rw [prod_eq_zero (mem_univ j) b,mul_zero]
    exact a

theorem multiply_sieve {α : Type*} (e : ι ⊕ κ ≃ η) (F : η → ℕ) (N : ℕ)
    (S : Finset α) (f : α → ι → SmoothLine) (v : SmoothLine) :
    sieveSum F (tensorSum S (extra e f v)) (Real.log N)⁻¹ =
      sieveSum (off e F) (tensorSum S f) (Real.log N)⁻¹ *
      ∏ j, sieveValue N (onSet e F j) v.f :=
  sieve_split e F N _ _ _ (fun _ _ => extra_value e S f v _)
end
end LargeGaps
