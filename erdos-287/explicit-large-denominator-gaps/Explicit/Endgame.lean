import Explicit.Scale
import Explicit.Factor
namespace Explicit
open LargeGaps Finset

theorem scale_window {M : ℕ} (hm : 6000 ≤ M) :
    0 < scale M ∧ scale M < M ∧ (M:ℝ) ≤ scale M * Real.exp 1 ∧
    M ≤ 3 * scale M ∧ 2.716 * (scale M:ℝ) < M := by
  have h : (6000:ℝ) ≤ M := by exact_mod_cast hm
  have lo : 0.368 * M ≤ (scale M:ℝ) := Nat.le_ceil _
  have hi : (scale M:ℝ) < 0.368 * M + 1 := Nat.ceil_lt_add_one (by positivity)
  have n : (0:ℝ) < scale M := by linarith
  refine ⟨by exact_mod_cast n,by exact_mod_cast (by linarith : (scale M:ℝ) < M),?_,?_,by linarith⟩
  · nlinarith [Real.exp_one_gt_d9]
  · exact_mod_cast (by linarith : (M:ℝ) ≤ 3*scale M)

theorem finish (pairs : ∀ M : ℕ, M₀ ≤ M → Adjacent (scale M) (multiplier dimension labels)) :
    Goal := by
  unfold Goal
  intro max_gap k hk s hs hfirst hu hM
  by_contra bad
  have short : ∀ i : Fin (k-1), s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩ ≤ 2 := by
    simpa using (show (univ.sup (fun i : Fin (k-1) =>
      s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩)) ≤ 2 from Nat.le_of_lt_succ (lt_of_not_ge bad))
  let M := s ⟨k-1,by omega⟩
  let N := scale M
  let C := multiplier dimension labels
  have m : onset dimension ≤ M := hM
  obtain ⟨hm,lg⟩ := log_scale dim_large (k := labels) rfl m
  obtain ⟨np,nm,lim,ub,room⟩ := scale_window hm
  obtain ⟨x,xl,xr,f,g⟩ := pairs M hM
  have xm : x < M := by exact_mod_cast (show (x:ℝ) < M by linarith only [xr,room])
  let A := univ.image s
  have ha : ∀ i ∈ A, 0 < i ∧ i ≤ M := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨lt_trans Nat.zero_lt_one (hfirst.trans_le (hs.monotone (Nat.zero_le j.val : (⟨0,by omega⟩ : Fin k) ≤ j))),
      hs.monotone (show j ≤ ⟨k-1,by omega⟩ by change j.val ≤ k-1; omega)⟩
  have unit : ∑ i ∈ A, (1 : ℝ)/i = 1 := by
    unfold A
    rwa [sum_image (fun _ _ _ _ eq => hs.injective eq)]
  obtain ⟨i,hi,il⟩ := touches_left A np nm lim (fun j h => (ha j h).2) unit
  have hit : ∃ y ∈ A, HasFactor N C y := by
    rcases cross hk s short x xm ⟨i,hi,il.trans xl⟩ with h|h
    · exact ⟨x,h,f⟩
    · exact ⟨x+1,h,g⟩
  obtain ⟨y,hy,p,hp,d,pl⟩ := hit
  have cp : 0 < C := multiplier_pos dim_large labels
  have big := factorial_room cp np lg pl
  have le : N ≤ p*C := by exact_mod_cast (div_le_iff₀ (by exact_mod_cast cp : (0:ℝ)<C)).mp pl
  have mb : M ≤ p * (3*C) := ub.trans ((Nat.mul_le_mul_left 3 le).trans_eq (by ring))
  exact obstruction hp big A (fun j h => ⟨(ha j h).1,(ha j h).2.trans mb⟩) unit ⟨y,hy,d⟩
end Explicit
