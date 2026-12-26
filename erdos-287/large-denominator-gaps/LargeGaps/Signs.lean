import LargeGaps.ShortPeriod
namespace LargeGaps
open Finset FourierTransform
open scoped SchwartzMap

theorem signs {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℤ → α) :
    (∑ l ∈ Icc (-(n:ℤ)) n, f l) =
    f 0 + (∑ l ∈ Icc 1 n, f (1*(l:ℤ))) + (∑ l ∈ Icc 1 n, f (-1*(l:ℤ))) := by
  let U := Icc (1:ℤ) n
  let V := Icc (-(n:ℤ)) (-1)
  have eq : Icc (-(n:ℤ)) n = insert 0 (U ∪ V) := by
    ext l
    simp only [U,V,mem_Icc,mem_insert,mem_union]
    omega
  have dis : Disjoint U V := disjoint_left.mpr fun l hl hv => by
    have := (mem_Icc.mp hl).1
    have := (mem_Icc.mp hv).2
    omega
  have out : (0:ℤ) ∉ U ∪ V := by simp [U,V]
  rw [eq,sum_insert out,sum_union dis,add_assoc]
  congr 2
  · symm
    apply sum_bij' (fun (x : ℕ) _ => (x:ℤ)) (fun y _ => y.toNat)
    · intro i hi; rw [mem_Icc] at hi ⊢; omega
    · intro i hi; rw [mem_Icc] at hi ⊢; omega
    · intro i hi; rw [mem_Icc] at hi; omega
    · intro i hi; rw [mem_Icc] at hi; omega
    · intro i _; rw [one_mul]
  · symm
    apply sum_bij' (fun (x : ℕ) _ => -(x:ℤ)) (fun y _ => (-y).toNat)
    · intro i hi; rw [mem_Icc] at hi ⊢; omega
    · intro i hi; rw [mem_Icc] at hi ⊢; omega
    · intro i hi; rw [mem_Icc] at hi; omega
    · intro i hi; rw [mem_Icc] at hi; omega
    · intro i _; rw [neg_one_mul]

theorem zero_term {q : ℕ} [NeZero q] (f : 𝓢(ℝ, ℂ)) (b w : ℝ) (j : ZMod q) :
    term f b w j 0 = (w:ℂ) * ∫ x : ℝ, f x := by
  simp [term,kernel,SchwartzMap.fourier_coe,Real.fourier_real_eq]

theorem outside_cut (N : ℕ) (l : ℤ) (h : l ∉ Icc (-((N^4:ℕ):ℤ)) (N^4:ℕ)) :
    (N:ℝ)^4 ≤ |(l:ℝ)| := by
  rw [mem_Icc] at h
  rw [le_abs]
  have e : ((N^4:ℕ):ℤ) ≤ l ∨ ((N^4:ℕ):ℤ) ≤ -l := by omega
  exact_mod_cast e
end LargeGaps
