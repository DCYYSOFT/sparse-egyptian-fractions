import Explicit.Pulled
import Explicit.TwoTotal
namespace Explicit
open Geometry Real Finset LargeGaps
noncomputable section
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w N k H p B : ℕ}

theorem twin_sieve {S : Finset (Above w)} {F : ι → ℕ} (hf : isolated F S)
    (A C : (ι → ℝ) → ℝ) (N : ℕ) :
    sieveSum F A (log N)⁻¹ * sieveSum F C (log N)⁻¹ =
      ∑ f : S → Pick ι, if hits F S f then twin S A C N f else 0 := by
  rw [sieveSum,sieveSum,sum_mul_sum,← sum_filter,← sum_product']
  symm
  apply sum_bij (fun f _ => (side (underlying S) f false,side (underlying S) f true))
  · intro f h
    have e := (mem_filter.mp h).2
    exact mem_product.mpr ⟨side_tuple hf.1 e false,side_tuple hf.1 e true⟩
  · exact fun _ _ _ _ e => side_inj S e
  · rintro ⟨r,s⟩ m
    obtain ⟨f,h,a,b⟩ := recover_pair hf (mem_product.mp m).1 (mem_product.mp m).2
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,h⟩,Prod.ext a b⟩
  · intros; rfl

namespace Design
variable (D : Design k H p) (e : ι → Label k) (A C : (ι → ℝ) → ℝ)

def pairedAt (N n : ℕ) :=
  LargeGaps.sieveSum (D.pulled e n) A (log N)⁻¹ * LargeGaps.sieveSum (D.pulled e n) C (log N)⁻¹

theorem twin_expand (u : Function.Injective e) (h : D.ceiling N ≤ B) (G : ℕ → ℝ) :
    (∑ n ∈ D.grid N, D.pairedAt e A C N n*G n) =
      ∑ f : D.poolAt B → Pick ι, twin (D.poolAt B) A C N f *
        ∑ n ∈ D.grid N, if hits (D.pulled e n) (D.poolAt B) f then G n else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro n a
  have v : ∀ i, D.F n i ≤ B := fun i =>
    (le_sup (f := D.F n) (mem_univ i)).trans ((le_sup
      (f := fun n => univ.sup (D.F n)) (mem_filter.mp a).1).trans h)
  rw [pairedAt,twin_sieve (D.pulled_isolated e u v),sum_mul]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero]
end Design
end
end Explicit
