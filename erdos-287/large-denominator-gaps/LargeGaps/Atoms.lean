import LargeGaps.Subpower
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
namespace LargeGaps
open Finset Filter
open scoped Topology

theorem divisor_weight {h : ℕ} (hh : 0 < h) {η K : ℝ} (he : 0 < η) (hk : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (F : Fin h → ℕ) (S : Finset (Fin h → ℕ))
      (w : (Fin h → ℕ) → ℝ), (∀ i, 0 < F i ∧ F i ≤ N^2) →
      (∀ z ∈ S, ∀ i, z i ∣ F i) → (∀ z ∈ S, ∀ i, 0 < z i) →
      (∀ z ∈ S, |w z| ≤ K) → (∑ z ∈ S, w z)^2 ≤ B * (N:ℝ)^(η/2) := by
  let ε := η/(8*h)
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hc,bound⟩ := divisor_subpower ep
  have cp : 0 < C := by linarith
  refine ⟨(C^h*K)^2,by positivity,?_⟩
  intro N F S w hf hd _ hw
  have sub : S ⊆ Fintype.piFinset (fun i => (F i).divisors) :=
    fun z hz => Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨hd z hz i,(hf i).1.ne'⟩
  have card : (S.card : ℝ) ≤ (C*((N:ℝ)^2)^ε)^h := by
    have a := card_le_card sub
    rw [Fintype.card_piFinset] at a
    apply (Nat.cast_le (α := ℝ)).mpr a |>.trans
    rw [Nat.cast_prod]
    have b : (∏ _i : Fin h, C*((N:ℝ)^2)^ε) = (C*((N:ℝ)^2)^ε)^h := by simp
    rw [← b]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    exact (bound _ (hf i).1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (hf i).2) ep.le) cp.le)
  have est : |∑ z ∈ S, w z| ≤ (C*((N:ℝ)^2)^ε)^h * K := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum hw).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card hk.le
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) est 2).trans
  have np : 0 ≤ (N:ℝ) := by positivity
  have exp : ((2:ℕ):ℝ)*ε*h*(2:ℕ) = η/2 := by
    unfold ε
    push_cast
    field_simp
    ring
  rw [mul_pow C,← Real.rpow_natCast_mul np,← Real.rpow_mul_natCast np,
    ← exp, Real.rpow_mul_natCast np _ 2]
  exact le_of_eq (by ring)

theorem atom_bound {η B c : ℝ} {h : ℕ} (he : 0 < η) (hb : 0 < B) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ W Z : ℝ, 0 ≤ W → W ≤ B*(N:ℝ)^(η/2) →
      c*N/(Real.log N)^h ≤ Z → W/Z ≤ (N:ℝ)^(-1+η) := by
  have lim := ((isLittleO_log_rpow_rpow_atTop h (show 0 < η/2 by positivity)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lim.eventually (gt_mem_nhds (div_pos hc hb)),eventually_gt_atTop 1]
    with N hN n W Z _ hw hz
  have nx : 1 < (N : ℝ) := by exact_mod_cast n
  have lp := Real.log_pos nx
  have np : 0 < (N:ℝ) := by linarith
  have u : Real.log N ^ (h:ℝ) / (N:ℝ)^(η/2) < c/B := hN
  rw [Real.rpow_natCast] at u
  have b := (div_lt_div_iff₀ (by positivity) hb).mp u
  have zp : 0 < Z := lt_of_lt_of_le (by positivity) hz
  apply (div_le_iff₀ zp).mpr
  apply hw.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (N:ℝ)^(-1+η)))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (N:ℝ)^(η/2) * (c * (N:ℝ)^(η/2)) := by
      linarith [mul_le_mul_of_nonneg_left b.le (by positivity : 0 ≤ (N:ℝ)^(η/2))]
    _ = c * (N:ℝ)^η := by
      rw [mul_left_comm,← Real.rpow_add np,add_halves]
    _ = _ := by
      rw [mul_left_comm]
      congr 1
      calc
        _ = (N:ℝ)^((-1+η)+1) := by ring_nf
        _ = _ := by rw [Real.rpow_add np, Real.rpow_one]
end LargeGaps
