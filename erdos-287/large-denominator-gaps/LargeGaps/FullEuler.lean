import LargeGaps.Prune
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*}

def dividedPair (w : ℕ) (x y : ℂ) (t : ℝ) :=
  zetaPair x y t / (∏ p ∈ below w, basicFactor x y t p)

def normalized (w : ℕ) (s : Finset ι) (e : ℝ) (x y : ι → ℂ) (t : ℝ) :=
  (∏ i ∈ s, dividedPair w (x i) (y i) t) *
    ∏' p : Above w, factor s e (phases x t) (phases y t) p

def raw (s : Finset ι) (e : ℝ) (x y : ι → ℂ) (t : ℝ) (p : ℕ) :=
  1+∑ i ∈ s, localU e (1/(p:ℝ)) (pWave p (x i) t) (pWave p (y i) t)

theorem partial_zeta (w : ℕ) (s : Finset ι) (x y : ι → ℂ) {t : ℝ} (tp : 0 < t)
    (hx : ∀ i ∈ s, 0 < (x i).re) (hy : ∀ i ∈ s, 0 < (y i).re) :
    HasProd (fun p : Above w => ∏ i ∈ s,
      basicFactor (x i) (y i) t ⟨p.val,p.property.1⟩)
      ((t:ℂ)^s.card * ∏ i ∈ s, dividedPair w (x i) (y i) t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a := hx i (mem_insert_self ..)
    have b := hy i (mem_insert_self ..)
    have one := prune w (f := basicFactor (x i) (y i) t) (extract_zeta tp a b)
      (basic_nonzero tp.le a.le b.le)
    have h := one.mul (ih (fun j hj => hx _ (mem_insert_of_mem hj))
      (fun j hj => hy _ (mem_insert_of_mem hj)))
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ]
    convert h using 1
    unfold dividedPair
    ring

theorem raw_product (w : ℕ) (s : Finset ι) {e : ℝ} (he : |e| ≤ 1)
    (x y : ι → ℂ) {t : ℝ} (tp : 0 < t)
    (hx : ∀ i ∈ s, 0 < (x i).re) (hy : ∀ i ∈ s, 0 < (y i).re) :
    HasProd (fun p : Above w => raw s e x y t p.val)
      ((t:ℂ)^s.card * normalized w s e x y t) := by
  have m := (factor_bound (w := w) s he (phases x t) (phases y t)
    (fun p i hi => pWave_bound p.property.1.pos (hx i hi).le tp.le)
    (fun p i hi => pWave_bound p.property.1.pos (hy i hi).le tp.le)).1
  rw [normalized,← mul_assoc]
  apply ((partial_zeta w s x y tp hx hy).mul m.hasProd).congr_fun
  intro p
  have nz : (∏ i ∈ s, basicFactor (x i) (y i) t ⟨p.val,p.property.1⟩) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => basic_nonzero tp.le (hx i hi).le (hy i hi).le _
  exact (mul_div_cancel₀ (raw s e x y t p.val) nz).symm
end
end LargeGaps
