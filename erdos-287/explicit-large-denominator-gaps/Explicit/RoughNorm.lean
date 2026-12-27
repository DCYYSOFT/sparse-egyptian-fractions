import Explicit.OrderNorm
namespace Explicit.Lattice
open Real Finset
noncomputable section
variable {m r : ℕ} {K : ℝ}
set_option maxRecDepth 8192

theorem good_head {d : ℕ} {i : ℕ} {x : Fin d → ℕ} (p : 0 < m)
    (h : good m (Fin.cons i x)) : (m:ℝ) ≤ 10^70*i := by
  have e := h 0
  simp only [coords,Fin.cons_zero] at e
  rw [lt_div_iff₀ (Nat.cast_pos.mpr p)] at e
  linarith

theorem ordered_one (r : ℕ) (f : (Fin 1 → ℕ) → ℝ) :
    ordered 1 r f = f (Fin.cons r Fin.elim0)/r := by
  by_cases h : r = 0
  · simp [h,ordered]
  rw [ordered,sum_eq_single_of_mem r (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h,le_rfl⟩)]
  · simp [ordered]
  · intro i a e
    simp [ordered,Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (mem_Ioc.mp a).2 e)]

theorem rough_norm (p : 0 < m) (k : 0 ≤ K) (d : ℕ) (b : r ≤ m)
    (f g : (Fin (d+1) → ℕ) → ℝ)
    (e : ∀ y, |f y-g y| ≤ K) (z : ∀ y, ¬good m y → f y = g y) :
    m*|ordered (d+1) r f-ordered (d+1) r g| ≤ (10^70)^(d+1)*K := by
  have y : (0:ℝ) < m := Nat.cast_pos.mpr p
  induction d generalizing r with
  | zero =>
    rw [ordered_one,ordered_one,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r),
      ← mul_div_assoc,pow_one]
    by_cases h : good m (Fin.cons r (Fin.elim0 : Fin 0 → ℕ))
    · have t := good_head p h
      have u : (0:ℝ) < r := by linarith
      rw [div_le_iff₀ u]
      exact (mul_le_mul t (e _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [z _ h,sub_self,abs_zero,mul_zero,zero_div];positivity
  | succ d ih =>
    rw [ordered,ordered,← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) y.le).trans ?_
    rw [mul_sum]
    let C := ((10:ℝ)^70)^(d+1+1)*K
    trans ∑ _i ∈ Ioc 0 r, C/m
    · refine sum_le_sum fun i t => ?_
      let F := fun x : Fin (d+1) → ℕ => f (Fin.cons i x)
      let G := fun x : Fin (d+1) → ℕ => g (Fin.cons i x)
      by_cases u : (m:ℝ) ≤ 10^70*i
      · have h := ih ((Nat.sub_le r i).trans b) F G (fun x => e _) (by
          intro x a
          exact z _ fun j => a fun q => by simpa [coords] using j q.succ)
        have a := (mem_Ioc.mp t).1
        have v : (0:ℝ) < i := Nat.cast_pos.mpr a
        rw [← sub_div,abs_div,abs_of_pos v,← mul_div_assoc,div_le_div_iff₀ v y]
        refine (mul_le_mul h u y.le (by positivity)).trans_eq ?_
        unfold C
        rw [pow_succ _ (d+1)]
        ring
      · have j : F = G := funext fun x => z _ fun h => u (good_head p h)
        change (m:ℝ)*|ordered _ _ F/i-ordered _ _ G/i| ≤ _
        rw [j,sub_self,abs_zero,mul_zero]
        unfold C
        positivity
    · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      have u : 0 ≤ C := by unfold C; positivity
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (div_nonneg u y.le)).trans_eq
        (mul_div_cancel₀ C y.ne')
end
end Explicit.Lattice
