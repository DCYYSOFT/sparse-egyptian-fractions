import Explicit.BoxBound
namespace Explicit.Mark
open Real Finset Products
noncomputable section
variable (g : Mesh) (j : ℕ) (Φ : (Entry → ℝ) → ℝ)
variable {N n : ℕ}
set_option maxRecDepth 8192

theorem full_accept (v : 0 < log N) (a : 0 < n) (b : log n ≤ 2*log N) (r : rough N n)
    (q : ℕ) (i : q ∈ n.primeFactors) : accepts (full.window N) q := by
  have t := Nat.prime_of_mem_primeFactors i
  have h := Nat.le_of_dvd a (Nat.dvd_of_mem_primeFactors i)
  exact ⟨t,(point_coord v t full.a full.b).mp ⟨r q i,(div_le_iff₀ v).mpr
    ((log_le_log (Nat.cast_pos.mpr t.pos) (Nat.cast_le.mpr h)).trans b)⟩⟩

theorem factor_two (a : 1 < n) (s : Squarefree n) (e : ¬ n.Prime) :
    2 ≤ n.primeFactors.card := by
  have t := Nat.prod_primeFactors_of_squarefree s
  by_contra! y
  rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by omega) with h|h
  · rw [card_eq_zero.mp h,prod_empty] at t
    omega
  obtain ⟨q,g⟩ := card_eq_one.mp h
  have r := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors by simp [g])
  rw [g,prod_singleton] at t
  exact e (t ▸ r)

theorem box_exact (v : 0 < log N) (a : 1 < n) (b : log n ≤ 2*log N)
    (r : rough N n) (s : Squarefree n) :
    boxTotal g j Φ N n = if n.Prime then 0 else snapped g j Φ N n := by
  classical
  have h := full_accept v (by omega : 0 < n) b r
  unfold boxTotal boxLayer
  simp_rw [box_identity g j Φ v s h]
  rw [sum_ite_eq]
  split
  next i =>
    have u : ¬ n.Prime := by
      intro p
      have y := (mem_Icc.mp i).1
      rw [p.primeFactors,card_singleton] at y
      omega
    rw [ite_eq_right u]
  next i =>
    have u : n.Prime := by
      by_contra e
      have z := layer_size (by omega : 0 < n) b v r
      exact i (mem_Icc.mpr ⟨factor_two a s e,by exact_mod_cast z⟩)
    rw [ite_eq_left u]
end
end Explicit.Mark
