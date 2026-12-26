import LargeGaps.Presieve
import Mathlib.Data.Nat.Totient
namespace LargeGaps
open Filter Finset
open scoped Topology
noncomputable section
variable {ι : Type*}

def modulus (w : ℕ) := ∏ p ∈ below w, p.val

theorem modulus_pos (w : ℕ) : 0 < modulus w := prod_pos (fun p _ => p.property.pos)

theorem totient_modulus (w : ℕ) :
    ((modulus w).totient:ℝ) = modulus w * unitDensity w := by
  let S := (below w).image (fun p : Nat.Primes => p.val)
  have inj : Set.InjOn (fun p : Nat.Primes => p.val) (below w) := fun _ _ _ _ => Subtype.ext
  have prod : modulus w = ∏ p ∈ S, p := by unfold S; rw [prod_image inj]; rfl
  have pf : (modulus w).primeFactors = S := by
    rw [prod]
    apply Nat.primeFactors_prod
    intro i hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    exact p.property
  have u := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (modulus w))
  rw [pf] at u
  unfold S at u
  rw [prod_image inj] at u
  push_cast at u
  simpa only [unitDensity,one_div] using u

def ratio (w d : ℕ) (e : ℝ) := (∏' p : Above w, density d e p)/(unitDensity w)^d

theorem ratio_positive {w d : ℕ} (hd : d ≤ w) : 0 < ratio w d 0 :=
  div_pos (density_product hd).2 (pow_pos (unitDensity_pos w) _)

theorem ratio_same (w d : ℕ) : ratio w d 1 / unitDensity w = ratio w (d+1) 0 := by
  unfold ratio
  simp_rw [same_density]
  rw [div_div,pow_succ]

theorem normalized_limit (w : ℕ) (s : Finset ι) {e : ℝ} (he : |e| ≤ 1)
    (hm : Multipliable (density (w := w) s.card e)) (x y : ι → ℂ)
    (hx : ∀ i ∈ s, 0 < (x i).re) (hy : ∀ i ∈ s, 0 < (y i).re) :
    Tendsto (normalized w s e x y) (𝓝[>] (0:ℝ))
      (𝓝 ((ratio w s.card e:ℂ)*∏ i ∈ s, x i*y i/(x i+y i))) := by
  have eq : (∏' p : Above w, (density s.card e p : ℂ)) =
      ((∏' p : Above w, density s.card e p : ℝ):ℂ) := by
    apply HasProd.tprod_eq
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hm.hasProd
    simpa only [HasProd,Function.comp_def,Complex.ofReal_prod] using h
  have h := wave_limit (w := w) s he x y (fun i hi => (hx i hi).le) (fun i hi => (hy i hi).le)
  rw [eq] at h
  have m := tendsto_finsetProd s (fun i hi => divided_limit w (hx i hi) (hy i hi))
  have z := m.mul h
  rw [prod_div_distrib,prod_const] at z
  unfold ratio
  rw [Complex.ofReal_div,Complex.ofReal_pow]
  unfold normalized
  convert z using 2
  ring
end
end LargeGaps
