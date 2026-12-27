import Explicit.PairCycle
namespace Explicit.Lattice
open Finset Polynomial
noncomputable section
abbrev SeqR := ℕ → ℝ
def Sampled (F : SeqR → ℝ) : Prop :=
  ∃ S : Finset ℕ, ∃ c : SeqR, ∀ x, F x = ∑ i ∈ S, c i*x i

namespace Sampled
variable {F G : SeqR → ℝ}

theorem coord (i : ℕ) : Sampled (fun x => x i) :=
  ⟨{i},fun _ => 1,by simp⟩

theorem zero : Sampled (fun _ => 0) := ⟨∅,fun _ => 0,by simp⟩

theorem scale (h : Sampled F) (a : ℝ) : Sampled (fun x => a*F x) := by
  obtain ⟨S,c,e⟩ := h
  exact ⟨S,fun i => a*c i,fun x => by simp only [e,mul_sum,mul_assoc]⟩

theorem right (h : Sampled F) (a : ℝ) : Sampled (fun x => F x*a) := by
  simpa only [mul_comm a] using h.scale a

theorem divide (h : Sampled F) (a : ℝ) : Sampled (fun x => F x/a) := by
  simpa only [div_eq_mul_inv] using h.right a⁻¹

theorem add (h : Sampled F) (k : Sampled G) : Sampled (fun x => F x+G x) := by
  obtain ⟨S,c,e⟩ := h
  obtain ⟨T,d,b⟩ := k
  refine ⟨S ∪ T,fun i => (if i ∈ S then c i else 0)+(if i ∈ T then d i else 0),fun x => ?_⟩
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,← sum_filter,e,b]
  rw [show (S ∪ T).filter (· ∈ S) = S by ext; simp,
    show (S ∪ T).filter (· ∈ T) = T by ext; simp]

theorem sub (h : Sampled F) (k : Sampled G) : Sampled (fun x => F x-G x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem sum {ι : Type*} (S : Finset ι) (f : ι → SeqR → ℝ) (e : ∀ i ∈ S, Sampled (f i)) :
    Sampled (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero
  | @insert i S h ih =>
    simp only [sum_insert h]
    exact (e i (mem_insert_self _ _)).add (ih (fun j t => e j (mem_insert_of_mem t)))

theorem ext (h : Sampled F) (k : Sampled G) (e : ∀ a : ℝ, F (fun i => a^i) = G (fun i => a^i))
    (x : SeqR) : F x = G x := by
  obtain ⟨S,c,v⟩ := h.sub k
  let P := ∑ i ∈ S, C (c i)*X^i
  have p : P = 0 := by
    apply Polynomial.funext
    intro a
    unfold P
    rw [eval_finsetSum,eval_zero]
    simpa only [eval_mul,eval_C,eval_pow,eval_X,e,sub_self] using (v (fun i => a^i)).symm
  apply sub_eq_zero.mp
  refine (v x).trans ?_
  refine sum_eq_zero fun i t => ?_
  have j := congrArg (lcoeff ℝ i) p
  unfold P at j
  simp only [map_sum,map_zero,lcoeff_apply,coeff_C_mul_X_pow,sum_ite_eq,t,ite_true] at j
  rw [j,zero_mul]
end Sampled
end
end Explicit.Lattice
