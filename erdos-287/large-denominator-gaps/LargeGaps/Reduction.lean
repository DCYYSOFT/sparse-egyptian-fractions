import LargeGaps.Obstruction
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LargeGaps
open Finset
def HasFactor (N : ℕ) (C : ℝ) (x : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ (N : ℝ) / C ≤ p

def TheoremOne : Prop :=
  ∀ c : ℝ, 8/3 < c → ∃ C : ℝ, 1 < C ∧ ∀ ε : ℝ, 0 < ε →
  ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → ∃ X : Finset ℕ,
    (N : ℝ) ^ (1 - ε) ≤ X.card ∧
    ∀ x ∈ X, N ≤ x ∧ (x : ℝ) + 1 ≤ c*N ∧ HasFactor N C x ∧ HasFactor N C (x+1)

def Target : Prop :=
  ∃ M₀ : ℕ,
  let max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  := Finset.sup Finset.univ (fun i : Fin (k - 1) =>
        s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩);
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
      M₀ ≤ s ⟨k - 1, by omega⟩ → 3 ≤ max_gap k s
theorem cross {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (short : ∀ i : Fin (k-1), s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩ ≤ 2)
    (x : ℕ) (lt : x < s ⟨k-1,by omega⟩) (lo : ∃ i ∈ univ.image s, i ≤ x) :
    x ∈ univ.image s ∨ x+1 ∈ univ.image s := by
  obtain ⟨_,h,hx⟩ := lo
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  let T := univ.filter (fun i => s i ≤ x)
  obtain ⟨i,hi,top⟩ := T.exists_max_image Fin.val ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have l := (mem_filter.mp hi).2
  have ne : i.val ≠ k-1 := fun e => lt.not_ge ((Fin.ext e : i = ⟨k-1,by omega⟩) ▸ l)
  let j' : Fin k := ⟨i.val+1,by omega⟩
  have h : x < s j' := by
    by_contra! le
    have := top j' (mem_filter.mpr ⟨mem_univ _,le⟩)
    simp [j'] at this
  have d : s j' - s i ≤ 2 := short ⟨i.val,by omega⟩
  by_cases e : s i = x
  · exact Or.inl (mem_image.mpr ⟨i,mem_univ _,e⟩)
  · exact Or.inr (mem_image.mpr ⟨j',mem_univ _,by omega⟩)

theorem reduction (input : TheoremOne) : Target := by
  obtain ⟨C,hC,H⟩ := input 2.71 (by norm_num)
  obtain ⟨n₀,large⟩ := H (1/2) (by norm_num)
  let B := ⌈3*C⌉₊
  let L := B * B.factorial
  refine ⟨3 * (n₀ + 1000 + ⌈L*C⌉₊), ?_⟩
  intro max_gap k hk s hs hfirst hu hM
  by_contra bad
  have short : ∀ i : Fin (k-1), s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩ ≤ 2 := by
    simpa using (show (univ.sup (fun i : Fin (k-1) =>
      s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩)) ≤ 2 from Nat.le_of_lt_succ (lt_of_not_ge bad))
  let M := s ⟨k-1,by omega⟩
  let N := ⌈(M : ℝ) / Real.exp 1⌉₊
  have e := Real.exp_pos 1
  have lim : (M : ℝ) ≤ N * Real.exp 1 := (div_le_iff₀ e).mp (Nat.le_ceil _)
  have ub : (M : ℝ) ≤ 3*N := lim.trans (by nlinarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) N])
  have ub' : M ≤ 3*N := by exact_mod_cast ub
  change 3 * (n₀ + 1000 + ⌈L*C⌉₊) ≤ M at hM
  have hn : 1000 ≤ N := by omega
  have hn' : (1000 : ℝ) ≤ N := by exact_mod_cast hn
  have room : 2.71 * (N : ℝ) ≤ M := by
    have a : (N : ℝ) < M / Real.exp 1 + 1 := Nat.ceil_lt_add_one (by positivity)
    have b := (lt_div_iff₀ e).mp (show (N : ℝ)-1 < M / Real.exp 1 by linarith)
    nlinarith [Real.exp_one_gt_d9]
  have nm : N < M := by exact_mod_cast (show (N : ℝ) < M by linarith)
  obtain ⟨X,count,good⟩ := large N (by omega)
  have xp := (Real.rpow_pos_of_pos (show (0 : ℝ) < N by linarith) _).trans_le count
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by exact_mod_cast xp)
  obtain ⟨xl,xr,f,g⟩ := good x hx
  have xm : x < M := by exact_mod_cast (show (x : ℝ) < M by linarith)
  let A := univ.image s
  have ha : ∀ i ∈ A, 0 < i ∧ i ≤ M := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨lt_trans Nat.zero_lt_one (hfirst.trans_le (hs.monotone (Nat.zero_le j.val : (⟨0,by omega⟩ : Fin k) ≤ j))),
      hs.monotone (show j ≤ ⟨k-1,by omega⟩ by change j.val ≤ k-1; omega)⟩
  have unit : ∑ i ∈ A, (1 : ℝ)/i = 1 := by
    unfold A
    rwa [sum_image (fun _ _ _ _ eq => hs.injective eq)]
  obtain ⟨i,hi,il⟩ := touches_left A (by omega) nm lim (fun j h => (ha j h).2) unit
  have hit : ∃ y ∈ A, HasFactor N C y := by
    rcases cross hk s short x xm ⟨i,hi,il.trans xl⟩ with h|h
    · exact ⟨x,h,f⟩
    · exact ⟨x+1,h,g⟩
  obtain ⟨y,hy,p,hp,d,pl⟩ := hit
  have cp : 0 < C := by linarith
  have np := (div_le_iff₀ cp).mp pl
  have big : L < p := by
    have z : (⌈L*C⌉₊ : ℝ) < N := by exact_mod_cast (show ⌈L*C⌉₊ < N by omega)
    exact_mod_cast lt_of_mul_lt_mul_right ((Nat.le_ceil _).trans_lt (z.trans_le np)) cp.le
  have mb : M ≤ p * B := by
    have z : 3*C ≤ (B : ℝ) := Nat.le_ceil _
    have a := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) p)
    exact_mod_cast (show (M : ℝ) ≤ p * (B : ℝ) by linarith)
  exact obstruction hp big A (fun j h => ⟨(ha j h).1,(ha j h).2.trans mb⟩) unit ⟨y,hy,d⟩
end LargeGaps
