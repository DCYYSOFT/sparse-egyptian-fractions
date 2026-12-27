import Explicit.PrimeMerge
import LargeGaps.TypeWeights
namespace Explicit.SieveBound
open LargeGaps Finset
noncomputable section
variable (l r : ℕ) (a b : ArithmeticFunction ℝ) (x : PrimitiveChar)
def probeAt := block (Ioc l r) (afVal a) x

theorem probeAt_add : probeAt l r (a+b) x = probeAt l r a x + probeAt l r b x := by
  simp only [probeAt,block,afVal,add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

theorem probeAt_sub : probeAt l r (a-b) x = probeAt l r a x - probeAt l r b x := by
  simp only [probeAt,block,afVal,(show ∀ n, (a-b) n = a n-b n from fun _ => rfl),
    Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem probeAt_mul : probeAt l r (a*b) x =
    sharpBlock (Ioc 0 r) (Ioc 0 r) (afVal a) (afVal b) l r x := by
  let S := Ioc 0 r
  let T := (S ×ˢ S).filter (fun i => l < i.1*i.2 ∧ i.1*i.2 ≤ r)
  let g := fun i : ℕ × ℕ => i.1*i.2
  let f := fun i : ℕ × ℕ => afVal a i.1 * afVal b i.2 * x.val (g i)
  have maps (i : ℕ × ℕ) (m : i ∈ T) : g i ∈ Ioc l r := mem_Ioc.mpr (mem_filter.mp m).2
  have e (n : ℕ) (m : n ∈ Ioc l r) : T.filter (fun i => g i = n) = n.divisorsAntidiagonal := by
    ext i
    obtain ⟨v,u⟩ := mem_Ioc.mp m
    have p : 0 < n := by omega
    rw [mem_filter,Nat.mem_divisorsAntidiagonal]
    refine ⟨fun t => ⟨t.2,p.ne'⟩,fun t => ⟨?_,t.1⟩⟩
    have tp := mul_ne_zero_iff.mp (show i.1*i.2 ≠ 0 from t.1 ▸ p.ne')
    have le := t.1.le.trans u
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero tp.1,
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero tp.2)).trans le⟩,mem_Ioc.mpr
        ⟨Nat.pos_of_ne_zero tp.2,(Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero tp.1)).trans le⟩⟩,
      t.1.symm ▸ v,le⟩
  trans ∑ i ∈ T, f i
  · rw [← sum_fiberwise_of_maps_to maps f]
    unfold probeAt block
    refine sum_congr rfl fun n m => ?_
    rw [e n m]
    simp only [afVal,ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun i t => ?_
    unfold f g afVal
    rw [(Nat.mem_divisorsAntidiagonal.mp t).1,Complex.ofReal_mul]
  · simp only [T,S,f,g,sharpBlock,sum_filter,sum_product]
end
end Explicit.SieveBound
