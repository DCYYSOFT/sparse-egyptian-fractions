import LargeGaps.Template
namespace LargeGaps
open Filter Finset

theorem placement {h : ℕ} (lo hi : ℕ → ℝ)
    (openings : ∀ i, 0 < i → i < h → 0 < lo i ∧ lo i < hi i)
    (sorted : ∀ i j, 0 < i → i < j → j < h → hi i ≤ lo j) :
    ∃ (Q K : ℕ) (b : ℕ → ℕ), 0 < K ∧ Pattern h Q b ∧
    (∀ p : ℕ, p.Prime → p ≤ h → p ∣ Q) ∧
    ∀ i, 0 < i → i < h → lo i < (K:ℝ)/b i ∧ (K:ℝ)/b i < hi i := by
  let Q := (h+1)*h.factorial
  have hq : h < Q := Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have small (p : ℕ) (hp : p.Prime) (ph : p ≤ h) : p ∣ Q :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos ph) _
  have total : ∀ᶠ L : ℕ in atTop, ∀ i ∈ Ico 1 h,
      (L:ℝ)/hi i+3 < L/lo i := by
    apply (eventually_all_finset _).mpr
    intro i ii
    obtain ⟨il,ih⟩ := mem_Ico.mp ii
    obtain ⟨lp,ord⟩ := openings i il ih
    have gap := sub_pos.mpr (one_div_lt_one_div_of_lt lp ord)
    obtain ⟨n,hn⟩ := exists_nat_gt (3/(1/lo i-1/hi i))
    filter_upwards [eventually_ge_atTop n] with L hL
    have u := (div_lt_iff₀ gap).mp (hn.trans_le (Nat.cast_le.mpr hL))
    simp only [div_eq_mul_inv,one_mul] at *
    linarith
  obtain ⟨L,wide,Lp⟩ := (total.and (eventually_gt_atTop 0)).exists
  let Y (i : ℕ) := ⌊(L:ℝ)/hi i⌋₊
  have upper (i) (il : 0 < i) (ih : i < h) : (Y i:ℝ)+3 < (L:ℝ)/lo i := by
    obtain ⟨a,d⟩ := openings i il ih
    have p := a.trans d
    exact (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)/hi i)) _).trans_lt
      (wide i (mem_Ico.mpr ⟨il,ih⟩))
  have lower (i) : (L:ℝ)/hi i < (Y i:ℝ)+1 := Nat.lt_floor_add_one _
  have order (i j) (ip : 0 < i) (ij : i < j) (jh : j < h) : Y j < Y i := by
    obtain ⟨a,d⟩ := openings i ip (ij.trans jh)
    have w := one_div_le_one_div_of_le (a.trans d) (sorted i j ip ij jh)
    have k := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) L)
    simp only [div_eq_mul_inv,one_mul] at k
    have z : (L:ℝ)/lo j ≤ (L:ℝ)/hi i := by simpa only [div_eq_mul_inv] using k
    exact_mod_cast (show (Y j : ℝ) < Y i by linarith [upper j (ip.trans ij) jh,lower i])
  obtain ⟨t,pt,b,pat,close⟩ := template hq small Y order 0
  have qp : 0 < Q := by omega
  let A := Q^h*t
  have ap : 0 < A := by unfold A; positivity
  refine ⟨Q,A*L,b,by positivity,pat,small,?_⟩
  intro i il ih
  obtain ⟨lp,d⟩ := openings i il ih
  have hp := lp.trans d
  obtain ⟨v,w⟩ := close i il ih
  have bp : 0 < b i := Nat.zero_lt_of_lt v
  have v' : (A:ℝ)*((Y i:ℝ)+1) < b i := by exact_mod_cast v
  have w' : (b i:ℝ) ≤ (A:ℝ)*((Y i:ℝ)+3) := by exact_mod_cast w
  have r := (lt_div_iff₀ lp).mp (upper i il ih)
  have l := (div_lt_iff₀ hp).mp (lower i)
  rw [Nat.cast_mul,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left w' lp.le,
      mul_lt_mul_of_pos_left r (by positivity : (0:ℝ)<A)]
  · linarith [mul_lt_mul_of_pos_right v' hp,
      mul_lt_mul_of_pos_left l (by positivity : (0:ℝ)<A)]
end LargeGaps
