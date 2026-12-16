import Erdos287.Rational
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace Erdos287.R9
open Finset

def max_gap (k : ℕ) (s : Fin k → ℕ) : ℕ :=
  Finset.sup Finset.univ (fun i : Fin (k-1) =>
    s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩)

private theorem cast_reciprocals (f : ℕ → ℕ) (n : ℕ) :
    (reciprocals f n : ℝ) = ∑ i ∈ range (n+1), (1 : ℝ)/f i := by
  induction n with
  | zero => simp [reciprocals]
  | succ n ih => simp [reciprocals, Finset.sum_range_succ, ih]

/-- From a counterexample to the exact frozen Fin statement, extract its
denominator set, the crossing property, and the verified small cutoff. -/
theorem counterexample {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ) (hs : StrictMono s)
    (h0 : 1 < s ⟨0, by omega⟩) (hu : ∑ i, (1 : ℝ)/s i = 1)
    (hg : ¬ 3 ≤ max_gap k s) :
    let M := s ⟨k-1, by omega⟩
    let A := univ.image s
    4137 < M ∧ (∀ i ∈ A, 0 < i ∧ i ≤ M) ∧
    (∑ i ∈ A, (1 : ℝ)/i = 1) ∧
    (∀ t, t < M → (∃ i ∈ A, i ≤ t) → t ∈ A ∨ t+1 ∈ A) := by
  classical
  dsimp only
  let f (j : ℕ) := s ⟨min j (k-1), by omega⟩
  have atIndex (i : Fin k) : f i.val = s i := by
    apply congrArg s
    apply Fin.ext
    exact Nat.min_eq_left (by omega)
  have hfirst : 2 ≤ f 0 := by
    have h : 2 ≤ s ⟨0, by omega⟩ := by omega
    simpa [f] using h
  have hlast : f (k-1) = s ⟨k-1, by omega⟩ := by simp [f]
  have step (i : ℕ) (hi : i < k-1) : f i < f (i+1) := by
    apply hs; change min i _ < min (i+1) _
    omega
  have short (i : ℕ) (hi : i < k-1) : f (i+1) ≤ f i + 2 := by
    have all : ∀ j : Fin (k-1), s ⟨j.val+1, by omega⟩ - s ⟨j.val, by omega⟩ ≤ 2 := by
      simpa [max_gap] using (show max_gap k s ≤ 2 by omega)
    have z := all ⟨i,hi⟩
    have a := atIndex (⟨i,by omega⟩ : Fin k)
    have b := atIndex (⟨i+1,by omega⟩ : Fin k)
    dsimp only at z a b
    omega
  have chain : Chain f (k-1) := ⟨by omega,hfirst,step,short⟩
  have sumf : reciprocals f (k-1) = 1 := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_one, cast_reciprocals, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [atIndex] using hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! small
    obtain ⟨i, hi, big⟩ := gap_of_unit_sum chain.two hfirst step (hlast ▸ small) sumf
    have := short i hi
    omega
  · rintro _ hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    have l := hs.monotone (show (⟨0,by omega⟩ : Fin k) ≤ j from Nat.zero_le _)
    exact ⟨by omega, hs.monotone (show j ≤ ⟨k-1,by omega⟩ from (by change j.val ≤ k-1; omega))⟩
  · rwa [sum_image (fun _ _ _ _ e => hs.injective e)]
  · rintro t ht ⟨i,hi,hit⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,he⟩ := chain.cover t (hlast ▸ ht) j.val (by omega) (atIndex j ▸ hit)
    have hm : f w ∈ univ.image s := by
      exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    exact he.elim (fun e => Or.inl (e ▸ hm)) (fun e => Or.inr (e ▸ hm))

end Erdos287.R9
