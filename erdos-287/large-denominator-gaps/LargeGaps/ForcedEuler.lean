import LargeGaps.Force
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} {P S : Finset (Above w)}

def agrees (g : P → Pick ι) (f : S → Pick ι) := ∀ p : S, ∀ h : p.val ∈ P, f p = g ⟨p.val,h⟩

def forcedRaw (g : P → Pick ι) (x y : ι → ℂ) (t : ℝ) (p : Above w) :=
  if h : p ∈ P then entry 1 x y t p.val (g ⟨p,h⟩) else raw univ 1 x y t p.val

theorem forced_bound (h : P ⊆ S) (hw : 12 * Fintype.card ι ≤ w)
    (g : P → Pick ι) (hg : ∀ p, g p ≠ none)
    {t : ℝ} (ht : 0 < t) {x y : ι → ℂ}
    (hx : ∀ i, 1 ≤ (x i).re) (hy : ∀ i, 1 ≤ (y i).re) :
    ‖∏ p ∈ S, forcedRaw g x y t p‖ ≤
      (4^P.card/(blanket P:ℝ))*‖∏ p ∈ S, raw univ 1 x y t p.val‖ := by
  rw [norm_prod,norm_prod,show 4^P.card/(blanket P:ℝ) =
      ∏ p ∈ S, if p ∈ P then (4:ℝ)/p.val else 1 by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr h,prod_div_distrib,prod_const,
      blanket,Nat.cast_prod],← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p _
  unfold forcedRaw
  split_ifs with m
  · apply (entry_small p ht hx hy (hg ⟨p,m⟩)).trans
    convert mul_le_mul_of_nonneg_left (raw_large p hw ht hx hy)
      (show (0:ℝ) ≤ 4/p.val by positivity) using 1
    ring
  · simp

open scoped Classical in
theorem forced_euler (g : P → Pick ι) (x y : ι → ℂ) (t : ℝ) (S : Finset (Above w)) :
    ∏ p ∈ S, forcedRaw g x y t p =
      ∑ f : S → Pick ι, if agrees g f then
        (denom true (jointMod (underlying S) f):ℂ)⁻¹ *
        signal (side (underlying S) f false) x t * signal (side (underlying S) f true) y t else 0 := by
  have r (p : Above w) : forcedRaw g x y t p =
      ∑ j : Pick ι, if ∀ m : p ∈ P, j = g ⟨p,m⟩ then entry 1 x y t p.val j else 0 := by
    by_cases a : p ∈ P
    · simp [forcedRaw,a]
    · simp [forcedRaw,a,local_choices]
  rw [prod_subtype S (p := fun p => p ∈ S) (fun _ => Iff.rfl)]
  simp_rw [r]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro f _
  split_ifs with m
  · rw [prod_congr rfl (g := fun p : S => entry 1 x y t p.val.val (f p))
      (fun p _ => ite_eq_left (m p))]
    simp only [entry,prod_mul_distrib]
    exact congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (cost_exact (underlying_prime S) (underlying_inj S) f true)
        (packet_product (underlying_prime S) (underlying_inj S) (fun p => mark false (f p)) x t))
      (packet_product (underlying_prime S) (underlying_inj S) (fun p => mark true (f p)) y t)
  · obtain ⟨p,hp⟩ := not_forall.mp m
    exact prod_eq_zero (mem_univ p) (ite_eq_right hp)
end
end LargeGaps
