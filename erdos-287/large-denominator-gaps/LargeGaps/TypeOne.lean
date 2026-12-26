import LargeGaps.LambdaPair
import LargeGaps.CharVariation
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def TypeOne (ψ : 𝓢(ℝ,ℂ)) (C : ℝ) :=
  ∀ {N X M R : ℕ} {I : Finset PrimitiveChar}, 0 < X → M ≤ X → closedWindow ψ N X →
    (∀ x ∈ I, x.q ≤ R) → (∀ x ∈ I, x.χ ≠ 1) →
    ∀ (a b : ArithmeticFunction ℝ) (K : ℝ), 0 ≤ K →
    (∀ n ∈ Ioc 0 M, |a n| ≤ K) →
    (∀ m ∈ Ioc M X, ∀ n ∈ Ioc 0 X, a m = 0 ∨ b n = 0 ∨ X < m*n) →
    MonotoneOn b (Set.Icc 1 X) → (∀ n ∈ Icc 1 X, 0 ≤ b n) →
    meanProbe ψ N X I (a*b) ≤ C*(R:ℝ)^3*M*K*(1+Real.log X)*b X

theorem type_one (ψ : 𝓢(ℝ,ℂ)) : ∃ C : ℝ, 0 < C ∧ TypeOne ψ C := by
  obtain ⟨C,hc,t⟩ := char_variation ψ
  refine ⟨C,hc,?_⟩
  intro N X M R I xp mx h q ne a b K kp ub cut mono nn
  have l := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
  have p := nn X (mem_Icc.mpr ⟨xp,le_rfl⟩)
  let A := K*(C*R*(1+Real.log X)*b X)
  have per (x : PrimitiveChar) (hx : x ∈ I) : ‖probe ψ N X (a*b) x‖ ≤ M*A := by
    have : NeZero x.q := ⟨x.pos.ne'⟩
    let f := fun m n => kernelAt ψ N (m*n)*(afVal a m*afVal b n*x.val (m*n))
    have e : probe ψ N X (a*b) x = ∑ m ∈ Ioc 0 M, ∑ n ∈ Ioc 0 X, f m n := by
      rw [probe_mul _ _ _ h]
      symm
      apply sum_subset (fun m u => mem_Ioc.mpr ⟨(mem_Ioc.mp u).1,(mem_Ioc.mp u).2.trans mx⟩)
      intro m hm no
      have s : m ∈ Ioc M X := mem_Ioc.mpr ⟨lt_of_not_ge fun y =>
        no (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,y⟩),(mem_Ioc.mp hm).2⟩
      apply sum_eq_zero
      intro n hn
      rcases cut m s n hn with z|z|z
      · simp [f,afVal,z]
      · simp [f,afVal,z]
      simp [f,h _ z]
    have bound (m : ℕ) (hm : m ∈ Ioc 0 M) : ‖∑ n ∈ Ioc 0 X, f m n‖ ≤ A := by
      have e' : ∑ n ∈ Ioc 0 X, f m n = afVal a m*x.val m*
          ∑ n ∈ Ioc 0 X, kernelAt ψ N (m*n)*(b n:ℂ)*x.χ (n:ZMod x.q) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        unfold f
        rw [x.mult]
        unfold afVal PrimitiveChar.val
        ring
      rw [e',norm_mul,norm_mul,afVal,Complex.norm_real,Real.norm_eq_abs]
      have w := t x.χ (ne x hx) N m X (mem_Ioc.mp hm).1 xp b mono nn
      apply mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (x.bound _)).trans (ub _ hm))
        _ (norm_nonneg _) kp
      apply w.trans
      gcongr
      exact q _ hx
    rw [e]
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum bound
  apply (sum_le_sum per).trans
  rw [sum_const,nsmul_eq_mul]
  have count : (I.card:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast PrimitiveChar.count q
  apply (mul_le_mul_of_nonneg_right count (by unfold A; positivity : 0 ≤ M*A)).trans
  unfold A
  exact le_of_eq (by ring)
end
end LargeGaps
