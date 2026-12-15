import Selection
open Finset
namespace E287

variable {k a o : ℕ} {g h : ℕ → ℕ}

private theorem local_translation (H : Prefix k a o g h k) (gm : Monotone g)
    (p : ℕ) (hp : p ∈ (edges k h).primeFactors) :
    ∃ u : ℕ, ∀ i j, i < j → j < k → ∀ n : ℕ, p ^ n ∣ h j - h i → p ^ n ∣ h j + u := by
  obtain ⟨pr,pd,pne⟩ := Nat.mem_primeFactors.mp hp
  by_cases le : p ≤ 4*k
  · refine ⟨0, ?_⟩
    intro i j ij jk n hd
    have eq := (Nat.modEq_iff_dvd' (H.inc gm i j ij jk).le).mpr hd
    have hi := small_divides (H.codes i (by omega)) (H.codes j jk) ij pr le eq
    rw [Nat.add_zero]
    exact (eq.dvd_iff (dvd_refl _)).mp hi
  obtain ⟨v,w,vw,wk,hw⟩ := edge_prime pr pd
  refine ⟨remDiff (edges k h) 0 (h w), ?_⟩
  intro i j ij jk n hd
  by_cases en : n = 0
  · simp [en]
  have dd : p ∣ h j - h i := (dvd_pow_self _ en).trans hd
  have e := H.unique p pr (by omega) v w i j vw wk ij jk hw dd
  subst w
  exact (hd.trans (edge_dvd h ij jk)).trans
    (Nat.modEq_zero_iff_dvd.mp (remDiff_spec _ _ _ (Nat.pos_of_ne_zero pne)))

theorem translate_all (H : Prefix k a o g h k) (gm : Monotone g) :
    ∃ u : ℕ, ∀ i j, i < j → j < k → h j - h i ∣ h j + u := by
  classical
  let E := edges k h
  have ep := edges_pos (H.inc gm)
  let r := fun p => if hp : p ∈ E.primeFactors then
    (local_translation H gm p hp).choose else 0
  obtain ⟨u,hu⟩ := crtFamily E.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun p => E.factorization p) r
  refine ⟨u, ?_⟩
  intro i j ij jk
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p n pr hd
  by_cases en : n = 0
  · simp [en]
  have d : p^n ∣ E := hd.trans (edge_dvd h ij jk)
  have hp := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self _ en).trans d,ep.ne'⟩
  have eq := (hu p hp).add_left (h j)
  apply (eq.dvd_iff (pow_dvd_pow p ((pr.pow_dvd_iff_le_factorization ep.ne').mp d))).mpr
  dsimp only [r]
  rw [dite_eq_left hp]
  exact (local_translation H gm p hp).choose_spec i j ij jk n hd

private theorem clean_shift {E : ℕ} (h : ℕ → ℕ) (x : ℕ) (po : primeChoice k o)
    (unit : o.Coprime E) :
    ∃ j ≤ k, ∀ i < k, o.Coprime (h i + (x + j*E)) := by
  classical
  rcases po with rfl|⟨pr,big⟩
  · exact ⟨0,Nat.zero_le _,fun _ _ => Nat.coprime_one_left _⟩
  by_contra! bad
  have hh : ∀ j : ℕ, ∃ i : ℕ, j ≤ k → i < k ∧ o ∣ h i + (x+j*E) := by
    intro j
    by_cases hj : j ≤ k
    · obtain ⟨i,hi,hb⟩ := bad j hj
      change ¬o.Coprime (h i + (x+j*E)) at hb
      rw [pr.coprime_iff_not_dvd,not_not] at hb
      exact ⟨i, fun _ => ⟨hi,hb⟩⟩
    · exact ⟨0,fun z => (hj z).elim⟩
  choose f hf using hh
  have v : (range (k+1)).card ≤ (range k).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      exact mem_range.mpr (hf j (show j ≤ k from Nat.le_of_lt_succ (mem_range.mp hj))).1
    · intro j hj l hl e
      have cj : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      have cl : l ≤ k := Nat.le_of_lt_succ (mem_range.mp hl)
      have hj' := Nat.modEq_zero_iff_dvd.mpr (hf j cj).2
      have hl' := Nat.modEq_zero_iff_dvd.mpr (hf l cl).2
      rw [e] at hj'
      have me := Nat.ModEq.add_left_cancel' x
        (Nat.ModEq.add_left_cancel' _ (hj'.trans hl'.symm))
      exact (Nat.ModEq.cancel_right_of_coprime unit me).eq_of_lt_of_lt (by omega) (by omega)
  simp at v

theorem translated (H : Prefix k a o g h k) (gm : Monotone g) (po : primeChoice k o) :
    ∃ u : ℕ, 0 < u ∧ u ≤ (k+2)*(edges k h) ∧ (∀ i < k, o.Coprime (h i + u)) ∧
    ∀ i j, i < j → j < k → h j - h i ∣ h j + u := by
  let E := edges k h
  have ep : 0 < E := edges_pos (H.inc gm)
  have unit : o.Coprime E := by
    rcases po with rfl|⟨pr,_⟩
    · exact Nat.coprime_one_left _
    apply pr.coprime_iff_not_dvd.mpr
    intro d
    obtain ⟨i,j,ij,jk,pd⟩ := edge_prime pr d
    exact H.clean i j ij jk pr pd
  obtain ⟨u,hu⟩ := translate_all H gm
  obtain ⟨j,hj,hg⟩ := clean_shift h (u%E+E) po unit
  refine ⟨u%E+E+j*E,by omega,?_,hg,?_⟩
  · have h1 := Nat.mod_lt u ep
    have h2 := Nat.mul_le_mul_right E hj
    change _ ≤ (k+2)*E
    nlinarith
  intro i l il lk
  have he : u%E+E+j*E ≡ u [MOD E] := by
    rw [Nat.add_mul_modulus_modEq_iff,Nat.add_modulus_modEq_iff]
    exact Nat.mod_modEq _ _
  exact ((he.add_left (h l)).dvd_iff (edge_dvd h il lk)).mpr (hu i l il lk)

end E287
