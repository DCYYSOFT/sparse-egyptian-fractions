import LargeGaps.Forms
import LargeGaps.Parameters
namespace LargeGaps
open Finset
noncomputable section

def sep (s : Frame) (K i j : ℕ) : ℝ := (K:ℝ)/s.b j - (K:ℝ)/s.b i

theorem layout {c : ℝ} (hc : 8/3 < c) (p : Parameters c)
    (h : ℕ) (group : ℕ → ℕ) (mono : Monotone group) :
    ∃ (s : Frame) (K : ℕ) (η : ℝ), s.h = h ∧ 0 < K ∧ 0 < η ∧
    (∀ i j, 0 < i → i < j → j < h → group i + p.m ≤ group j →
      group j + p.m ≤ group i + p.g → (i,j) ∈ s.E) ∧
    ∀ e ∈ s.E, sep s K e.1 e.2 < 1 ∧ 1+η < c*sep s K e.1 e.2 := by
  let w := (1-p.step*((p.g:ℝ)-p.m))/(2*((h:ℝ)+1))
  have cp : 0 < c := by linarith
  have sp := p.sp
  have wp : 0 < w := div_pos (sub_pos.mpr p.far) (by positivity)
  have width : w*((h:ℝ)+1) < 1-p.step*((p.g:ℝ)-p.m) := by
    have eq : w*(2*((h:ℝ)+1)) = 1-p.step*((p.g:ℝ)-p.m) := div_mul_cancel₀ _ (by positivity)
    linarith [p.far]
  let lo (i : ℕ) : ℝ := 1+p.step*group i+w*i
  let hi (i : ℕ) := lo i+w
  have order (i j) (_ : 0 < i) (ij : i < j) (_ : j < h) : hi i ≤ lo j := by
    have a := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (mono ij.le)) sp.le
    have b := mul_le_mul_of_nonneg_left
      (show (i:ℝ)+1 ≤ j by exact_mod_cast ij) wp.le
    unfold hi lo
    linarith
  obtain ⟨Q,K,b,kp,pat,small,placed⟩ := placement (h := h) lo hi
    (fun i _ _ => by unfold hi lo; exact ⟨by positivity,by linarith⟩) order
  let E : Edges := (Ico 1 h ×ˢ Ico 1 h).filter (fun e =>
    e.1 < e.2 ∧ group e.1+p.m ≤ group e.2 ∧ group e.2+p.m ≤ group e.1+p.g)
  have ok : valid h E := by
    intro e he
    obtain ⟨z,ij,_⟩ := mem_filter.mp he
    exact ⟨(mem_Ico.mp (mem_product.mp z).1).1,ij,(mem_Ico.mp (mem_product.mp z).2).2⟩
  let s : Frame := ⟨h,Q,b,E,pat,small,ok⟩
  let η := (c*p.step*p.m-1)/2
  refine ⟨s,K,η,rfl,kp,by unfold η; linarith [p.near],?_,?_⟩
  · intro i j ip ij jh a d
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨ip,ij.trans jh⟩,
      mem_Ico.mpr ⟨ip.trans ij,jh⟩⟩,ij,a,d⟩
  · rintro ⟨i,j⟩ he
    obtain ⟨ip,ij,jh⟩ := (show 0 < i ∧ i < j ∧ j < h from ok _ he)
    obtain ⟨l,r⟩ := (show group i+p.m ≤ group j ∧ group j+p.m ≤ group i+p.g
      from (mem_filter.mp (show (i,j) ∈ E from he)).2.2)
    have a := placed i ip (ij.trans jh)
    have d := placed j (ip.trans ij) jh
    unfold hi lo at a d
    change (K:ℝ)/b j - (K:ℝ)/b i < 1 ∧ 1+η < c*((K:ℝ)/b j - (K:ℝ)/b i)
    constructor
    · have t := mul_le_mul_of_nonneg_left
        (show (group j:ℝ)+p.m ≤ group i+(p.g:ℝ) by exact_mod_cast r) sp.le
      have m := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr jh.le) wp.le
      linarith [mul_nonneg wp.le (Nat.cast_nonneg (α := ℝ) i)]
    · have t := mul_le_mul_of_nonneg_left
        (show (group i:ℝ)+p.m ≤ group j by exact_mod_cast l) sp.le
      have m := mul_le_mul_of_nonneg_left (show (i:ℝ)+1 ≤ j by exact_mod_cast ij) wp.le
      have z : p.step*p.m < (K:ℝ)/b j - (K:ℝ)/b i := by linarith
      unfold η
      linarith [mul_lt_mul_of_pos_left z cp,p.near]
end
end LargeGaps
