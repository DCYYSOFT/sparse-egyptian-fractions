import Explicit.CoeffTotal
namespace Explicit
open Real LargeGaps Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s t : ℝ} {N w : ℕ} (S : Finset (Above w))
def twin (F G : (ι → ℝ) → ℝ) (N : ℕ) (f : S → Pick ι) :=
  realCoeff F (log N)⁻¹ (side (underlying S) f false) *
  realCoeff G (log N)⁻¹ (side (underlying S) f true)

theorem two_total (F G : (ι → ℝ) → ℝ) (g : ∀ x, (∀ i, 0 ≤ x i) → |F x| ≤ 1)
    (k : ∀ x, (∀ i, 0 ≤ x i) → |G x| ≤ 1)
    (b : narrow F s) (c : narrow G t) (u : s ≤ 1) (v : t ≤ 1) (h : 1 < N) :
    ∑ f : S → Pick ι, |twin S F G N f| ≤ (N:ℝ)^(s+t) * (1+log N)^(2*Fintype.card ι) := by
  let j := fun f : S → Pick ι => (side (underlying S) f false,side (underlying S) f true)
  let A := univ.image j
  have e : A ⊆ (A.image Prod.fst) ×ˢ (A.image Prod.snd) :=
    fun x r => mem_product.mpr ⟨mem_image_of_mem _ r,mem_image_of_mem _ r⟩
  have a := coeff_total F g b u h (A.image Prod.fst) (by
    intro x m
    obtain ⟨_,y,rfl⟩ := mem_image.mp m
    obtain ⟨f,_,rfl⟩ := mem_image.mp y
    exact fun _ => allocated_pos (underlying_prime S) _ _)
  have d := coeff_total G k c v h (A.image Prod.snd) (by
    intro x m
    obtain ⟨_,y,rfl⟩ := mem_image.mp m
    obtain ⟨f,_,rfl⟩ := mem_image.mp y
    exact fun _ => allocated_pos (underlying_prime S) _ _)
  have q : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  trans ∑ z ∈ A, |realCoeff F (log N)⁻¹ z.1| * |realCoeff G (log N)⁻¹ z.2|
  · rw [show A = univ.image j from rfl,sum_image (side_inj S).injOn]
    simp only [twin,abs_mul,j,le_refl]
  refine (sum_le_sum_of_subset_of_nonneg e fun _ _ _ => by positivity).trans ?_
  rw [sum_product]
  dsimp only
  rw [← sum_mul_sum,rpow_add q,mul_comm 2,pow_mul,sq,mul_mul_mul_comm]
  exact mul_le_mul a d (sum_nonneg fun _ _ => abs_nonneg _) ((sum_nonneg fun _ _ => abs_nonneg _).trans a)
end
end Explicit
