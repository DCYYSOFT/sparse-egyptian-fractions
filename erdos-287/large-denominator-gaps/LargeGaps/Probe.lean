import LargeGaps.Controls
namespace LargeGaps
open Finset
open scoped SchwartzMap
noncomputable section

def kernelAt (ψ : 𝓢(ℝ,ℂ)) (N n : ℕ) := ψ (Real.log n - Real.log N)
def closedWindow (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) := ∀ n > X, kernelAt ψ N n = 0

def probe (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) (a : ArithmeticFunction ℝ) (x : PrimitiveChar) :=
  ∑ n ∈ Ioc 0 X, kernelAt ψ N n * (afVal a n * x.val n)

variable {ψ : 𝓢(ℝ,ℂ)} {N X : ℕ} (a b : ArithmeticFunction ℝ) (x : PrimitiveChar)

theorem probe_add (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) :
    probe ψ N X (a+b) x = probe ψ N X a x + probe ψ N X b x := by
  simp only [probe,afVal,add_apply,Complex.ofReal_add,add_mul,mul_add,sum_add_distrib]

theorem probe_sub (ψ : 𝓢(ℝ,ℂ)) (N X : ℕ) :
    probe ψ N X (a-b) x = probe ψ N X a x - probe ψ N X b x := by
  simp only [probe,afVal,(show ∀ n, (a-b) n = a n-b n from fun _ => rfl),Complex.ofReal_sub,sub_mul,mul_sub,sum_sub_distrib]

theorem probe_mul (h : closedWindow ψ N X) :
    probe ψ N X (a*b) x = bilinearBlock ψ N (Ioc 0 X) (Ioc 0 X) (afVal a) (afVal b) x := by
  let S := Ioc 0 X
  let T := (S ×ˢ S).filter (fun i => i.1*i.2 ≤ X)
  let g := fun i : ℕ × ℕ => i.1*i.2
  let f := fun i : ℕ × ℕ => kernelAt ψ N (g i)*(afVal a i.1 * afVal b i.2 * x.val (g i))
  have maps (i : ℕ × ℕ) (m : i ∈ T) : g i ∈ S := by
    obtain ⟨u,v⟩ := mem_filter.mp m
    obtain ⟨l,r⟩ := mem_product.mp u
    exact mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp l).1 (mem_Ioc.mp r).1,v⟩
  have e (n : ℕ) (m : n ∈ S) : T.filter (fun i => g i = n) = n.divisorsAntidiagonal := by
    ext i
    obtain ⟨p,l⟩ := mem_Ioc.mp m
    rw [mem_filter,Nat.mem_divisorsAntidiagonal]
    refine ⟨fun t => ⟨t.2,p.ne'⟩,fun t => ⟨?_,t.1⟩⟩
    have tp := mul_ne_zero_iff.mp (show i.1*i.2 ≠ 0 from t.1 ▸ p.ne')
    have le := t.1.le.trans l
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero tp.1,
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero tp.2)).trans le⟩,mem_Ioc.mpr
        ⟨Nat.pos_of_ne_zero tp.2,(Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero tp.1)).trans le⟩⟩,le⟩
  trans ∑ i ∈ T, f i
  · rw [← sum_fiberwise_of_maps_to maps f]
    apply sum_congr rfl
    intro n m
    rw [e n m]
    simp only [afVal,ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i u
    have j : g i = n := (Nat.mem_divisorsAntidiagonal.mp u).1
    simp only [f,j,afVal,Complex.ofReal_mul]
  · unfold bilinearBlock
    rw [← sum_product']
    apply sum_subset (filter_subset _ _)
    intro i hi no
    have lt : X < g i := lt_of_not_ge fun t => no (mem_filter.mpr ⟨hi,t⟩)
    unfold f
    rw [h _ lt,zero_mul]
end
end LargeGaps
