import Explicit.PointSieve
namespace Explicit.Products
open Real Finset
noncomputable section
variable {T : ℝ} {r n : ℕ}

def squareCover (T : ℝ) (r : ℕ) :=
  (Ico (⌊T⌋₊+1) (r+1)).biUnion fun d => (Ioc 0 (r/(d*d))).image (fun k => k*(d*d))

theorem covered (a : 0 < n) (b : n ≤ r) (h : ∀ d ∈ n.primeFactors, T < d)
    (e : ¬ Squarefree n) : n ∈ squareCover T r := by
  rw [Nat.squarefree_iff_prime_squarefree] at e
  push Not at e
  obtain ⟨d,p,j⟩ := e
  have k := Nat.le_of_dvd a j
  have u := (Nat.le_mul_of_pos_right d p.pos).trans (k.trans b)
  have v := h d (Nat.mem_primeFactors.mpr ⟨p,(dvd_mul_right d d).trans j,a.ne'⟩)
  have y : ⌊T⌋₊ < d := by
    by_cases z : 0 ≤ T
    · exact (Nat.floor_lt z).mpr v
    rw [Nat.floor_of_nonpos (by linarith)]
    exact p.pos
  exact mem_biUnion.mpr ⟨d,mem_Ico.mpr ⟨y,Nat.lt_succ_of_le u⟩,
    mem_image.mpr ⟨n/(d*d),mem_Ioc.mpr ⟨Nat.div_pos k (mul_pos p.pos p.pos),
      Nat.div_le_div_right b⟩,Nat.div_mul_cancel j⟩⟩

theorem square_cover_bound (a : 0 < T) (r : ℕ) :
    ((squareCover T r).card:ℝ) ≤ 2*r/T := by
  let f := fun d : ℕ => 2*(r:ℝ)/d
  by_cases h : ⌊T⌋₊+1 ≤ r+1
  · refine (Nat.cast_le.mpr (card_biUnion_le (s := Ico (⌊T⌋₊+1) (r+1)))).trans ?_
    rw [Nat.cast_sum]
    trans ∑ d ∈ Ico (⌊T⌋₊+1) (r+1), (f d-f (d+1))
    · refine sum_le_sum fun d i => ?_
      have p : (1:ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Ico.mp i).1
      have y : (0:ℝ) < d := by linarith
      refine (Nat.cast_le.mpr card_image_le).trans ?_
      rw [Nat.card_Ioc,Nat.sub_zero]
      refine Nat.cast_div_le.trans ?_
      unfold f
      rw [Nat.cast_mul,Nat.cast_add_one]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) r)]
    · have e := sum_Ico_sub f h
      rw [← neg_inj,← sum_neg_distrib] at e
      simp only [neg_sub] at e
      rw [e]
      unfold f
      rw [Nat.cast_add_one]
      exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) a (Nat.lt_floor_add_one T).le)
  · rw [squareCover,Ico_eq_empty_of_le (le_of_not_ge h)]
    simp
    positivity
end
end Explicit.Products
