import LargeGaps.ExtractZeta
namespace LargeGaps
open Finset
noncomputable section

def below (w : ℕ) : Finset Nat.Primes := (range (w+1)).subtype Nat.Prime

theorem prune (w : ℕ) {f : Nat.Primes → ℂ} {c : ℂ} (h : HasProd f c)
    (nz : ∀ p, f p ≠ 0) : HasProd (fun p : Above w => f ⟨p.val,p.property.1⟩)
      (c / ∏ p ∈ below w, f p) := by
  let g (p : Nat.Primes) := if p ∈ below w then (1:ℂ) else f p
  have hu := h.congr_cofinite₀ (g := g) (s := below w) (fun p _ => nz p)
    (fun p hp => (ite_eq_right hp).symm)
  have one : ∏ p ∈ below w, g p = 1 := prod_eq_one (fun p hp => ite_eq_left hp)
  rw [one,one_div,← div_eq_mul_inv] at hu
  let i (p : Above w) : Nat.Primes := ⟨p.val,p.property.1⟩
  have inj : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) e)
  have out (p : Nat.Primes) (no : p ∉ Set.range i) : g p = 1 := by
    apply ite_eq_left
    apply mem_subtype.mpr
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (le_of_not_gt fun u => no ⟨⟨p.val,p.property,u⟩,rfl⟩)
  apply ((inj.hasProd_iff out).mpr hu).congr_fun
  intro p
  have high : i p ∉ below w := fun e =>
    (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp (mem_subtype.mp e)))) p.property.2
  exact (ite_eq_right high).symm

def basicFactor (x y : ℂ) (t : ℝ) (p : Nat.Primes) :=
  localZ (1/(p.val:ℝ)) (pWave p.val x t) (pWave p.val y t)

theorem basic_nonzero {x y : ℂ} {t : ℝ} (tp : 0 ≤ t) (hx : 0 ≤ x.re) (hy : 0 ≤ y.re)
    (p : Nat.Primes) : basicFactor x y t p ≠ 0 := by
  have h : 1/(p.val:ℝ) ≤ 1/2 := above_half (w := 0) ⟨p.val,p.property,p.property.pos⟩
  have u := (local_z_bounds (by positivity) h (pWave_bound p.property.pos hx tp)
    (pWave_bound p.property.pos hy tp)).1
  exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/6) u)
end
end LargeGaps
