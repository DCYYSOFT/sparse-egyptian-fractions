import Foundation

open Finset
namespace E287
variable {ι : Type*}

private theorem mass_lt (s : Finset ι) (w : ι → ℝ) {c : ℝ} (ne : s.Nonempty)
    (h : ∀ i ∈ s, w i < c) : ∑ i ∈ s, w i < s.card * c := by
  simpa using sum_lt_sum_of_nonempty ne h

private theorem mass_le (s : Finset ι) (w : ι → ℝ) {c : ℝ}
    (h : ∀ i ∈ s, w i ≤ c) : ∑ i ∈ s, w i ≤ s.card * c := by
  simpa using sum_le_sum h

private theorem light_lower (s : Finset ι) (w : ι → ℝ)
    (hs : 2 ≤ s.card)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/4 < w i + w j) :
    (s.card : ℝ) / 8 < ∑ i ∈ s, w i := by
  classical
  obtain ⟨i, hi, hm⟩ := exists_min_image s w (card_pos.mp (by omega))
  have her := card_erase_add_one hi
  have hn : (s.erase i).Nonempty := card_pos.mp (by omega)
  have hc : ((s.erase i).card : ℝ) + 1 = s.card := by exact_mod_cast her
  have hk : 1 ≤ ((s.erase i).card : ℝ) := by exact_mod_cast (show 1 ≤ (s.erase i).card by omega)
  by_cases small : w i ≤ 1/8
  · have hl : ∀ j ∈ s.erase i, 1/4 - w i < w j := by
      intro j hj
      obtain ⟨hj1,hj2⟩ := mem_erase.mp hj
      linarith [hp i hi j hj2 hj1.symm]
    have hh := sum_lt_sum_of_nonempty hn hl
    simp only [sum_const, nsmul_eq_mul] at hh
    nlinarith [sum_erase_add s w hi, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr small)]
  · have hh := sum_lt_sum_of_nonempty (s := s) ⟨i,hi⟩
      (fun j hj => (lt_of_not_ge small).trans_le (hm j hj))
    simp only [sum_const, nsmul_eq_mul] at hh
    linarith

/-- A large singleton or a subfamily of mass in the closed target interval. -/
theorem sharp_grouping (σ : ℝ) (hσ : 2/7 ≤ σ) (hu : σ < 1/3)
    (s : Finset ι) (w : ι → ℝ) (hn : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s, w i = 1) :
    (∃ i ∈ s, σ ≤ w i) ∨
    ∃ t ⊆ s, 1-3*σ ≤ ∑ i ∈ t, w i ∧ ∑ i ∈ t, w i ≤ 1/4 := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_contra! bad
    obtain ⟨single, gap⟩ := bad
    have low : ∀ t ⊆ s, ∑ i ∈ t, w i ≤ 1/4 → ∑ i ∈ t, w i < 1-3*σ := by
      intro t ts small
      by_contra! big
      exact (not_lt_of_ge small) (gap t ts big)
    have pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/4 < w i + w j := by
      intro i hi j hj hij
      by_contra! merge
      let v := fun l => if l = j then w i + w l else w l
      have lift (t : Finset ι) (ts : t ⊆ s.erase i) :
          ∃ u ⊆ s, ∑ l ∈ t, v l = ∑ l ∈ u, w l := by
        have hi' : i ∉ t := fun h => notMem_erase i s (ts h)
        by_cases jt : j ∈ t
        · refine ⟨insert i t, insert_subset hi (ts.trans (erase_subset ..)), ?_⟩
          have eq : ∑ l ∈ t.erase j, v l = ∑ l ∈ t.erase j, w l :=
            sum_congr rfl (fun l hl => ite_eq_right (mem_erase.mp hl).1)
          rw [sum_insert hi']
          have vj : v j = w i + w j := ite_eq_left rfl
          linarith [sum_erase_add t w jt, sum_erase_add t v jt]
        · exact ⟨t,ts.trans (erase_subset ..),sum_congr rfl fun l hl =>
            ite_eq_right (show l ≠ j from fun he => jt (he ▸ hl))⟩
      have hj' := mem_erase.mpr ⟨hij.symm,hj⟩
      have hv : ∑ l ∈ s.erase i, v l = 1 := by
        have eq : ∑ l ∈ (s.erase i).erase j, v l = ∑ l ∈ (s.erase i).erase j, w l :=
          sum_congr rfl (fun l hl => ite_eq_right (mem_erase.mp hl).1)
        have vj : v j = w i + w j := ite_eq_left rfl
        linarith [sum_erase_add s w hi, sum_erase_add (s.erase i) w hj',
          sum_erase_add (s.erase i) v hj']
      have hn' : ∀ l ∈ s.erase i, 0 ≤ v l := by
        intro l hl
        exact ite_nonneg (add_nonneg (hn i hi) (hn l (mem_erase.mp hl).2)) (hn l (mem_erase.mp hl).2)
      rcases ih _ (erase_ssubset hi) v hn' hv with ⟨l,hl,hbig⟩ | ⟨t,ts,ha,hb⟩
      · by_cases e : l = j
        · subst l
          rw [show v j = w i + w j from ite_eq_left rfl] at hbig
          linarith
        · exact (not_le_of_gt (single l (mem_erase.mp hl).2)) (by simpa [v,e] using hbig)
      · obtain ⟨u,us,eq⟩ := lift t ts
        rw [eq] at ha hb
        exact (not_lt_of_ge hb) (gap u us ha)
    let a := s.filter (fun i => 1/4 < w i)
    let b := s.filter (fun i => ¬1/4 < w i)
    have sm : ∑ i ∈ a, w i + ∑ i ∈ b, w i = 1 :=
      (sum_filter_add_sum_filter_not s (fun i => 1/4 < w i) w).trans ht
    have ah : ∀ i ∈ a, w i < σ := fun i hi => single i (mem_filter.mp hi).1
    have bh : ∀ i ∈ b, w i < 1-3*σ := by
      intro i hi
      obtain ⟨hs,hp⟩ := mem_filter.mp hi
      simpa using low {i} (singleton_subset_iff.mpr hs) (by simpa using le_of_not_gt hp)
    have al : (a.card : ℝ)/4 ≤ ∑ i ∈ a, w i := by
      have e := sum_le_sum (s := a) (fun i hi => le_of_lt (show 1/4 < w i from (mem_filter.mp hi).2))
      simp only [sum_const,nsmul_eq_mul] at e
      linarith
    have bn : 0 ≤ ∑ i ∈ b, w i := sum_nonneg (fun i h => hn i (mem_filter.mp h).1)
    have ac : a.card ≤ 3 := by
      by_contra! h
      have h4 : (4:ℝ) ≤ a.card := by exact_mod_cast h
      have e := sum_lt_sum_of_nonempty (s := a) (card_pos.mp (by omega))
        (fun i hi => (show 1/4 < w i from (mem_filter.mp hi).2))
      simp only [sum_const,nsmul_eq_mul] at e
      linarith
    have nmax : 2*a.card + b.card ≤ 7 := by
      by_cases e : 2 ≤ b.card
      · have f := light_lower b w e (fun i hi j hj => pair i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
        have g : 2*(a.card : ℝ) + b.card < 8 := by linarith
        have : 2*a.card+b.card < 8 := by exact_mod_cast g
        omega
      · omega
    have total : 1 < (a.card : ℝ)*σ + b.card*(1-3*σ) := by
      by_cases e : a.Nonempty
      · linarith [mass_lt a w e ah, mass_le b w (fun i h => (bh i h).le)]
      · have f : b.Nonempty := by
          by_contra g
          simp [not_nonempty_iff_eq_empty.mp e,not_nonempty_iff_eq_empty.mp g] at sm
        linarith [mass_le a w (fun i h => (ah i h).le),mass_lt b w f bh]
    have h1 : 2*(a.card : ℝ) + b.card ≤ 7 := by exact_mod_cast nmax
    have h2 : (a.card : ℝ) ≤ 3 := by exact_mod_cast ac
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1-3*σ by linarith),
      mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 7*σ-2 by linarith)]

/-- The lower endpoint cannot be decreased with the other endpoint fixed. -/
theorem grouping_sharp (σ : ℝ) (lo : 1/4 ≤ σ) (hi : σ < 2/7) :
    (∑ _i ∈ range 7, (1:ℝ)/7) = 1 ∧ (∀ i ∈ range 7, (1:ℝ)/7 < σ) ∧
    ∀ t ⊆ range 7, (∑ _i ∈ t, (1:ℝ)/7) ≤ 1/4 →
      (∑ _i ∈ t, (1:ℝ)/7) < 1-3*σ := by
  refine ⟨by norm_num, fun _ _ => by linarith, ?_⟩
  intro t _ h
  simp only [sum_const,nsmul_eq_mul] at h ⊢
  have : (t.card : ℝ) < 2 := by linarith
  have hc : t.card < 2 := by exact_mod_cast this
  have : (t.card : ℝ) ≤ 1 := by exact_mod_cast (show t.card ≤ 1 by omega)
  linarith

end E287
