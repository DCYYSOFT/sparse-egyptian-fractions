import LargeGaps.Recover
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} {S : Finset (Above w)} {F : ι → ℕ}

theorem recover_side (hf : isolated F S) {r : ι → ℕ} (hr : r ∈ squareTuples F)
    {f : S → Pick ι} (b : Bool)
    (h : ∀ p i, mark b (f p) = some i ↔ underlying S p ∣ r i) :
    side (underlying S) f b = r := by
  funext i
  obtain ⟨hd,hs⟩ := (mem_squareTuples hf.1).mp hr i
  have eq : pool (underlying S) (fun p => mark b (f p)) i = (r i).primeFactors := by
    ext q
    constructor
    · intro m
      obtain ⟨p,hp,rfl⟩ := mem_image.mp m
      exact (underlying_prime S p).mem_primeFactors ((h p i).mp (mem_filter.mp hp).2)
        (Nat.pos_of_dvd_of_pos hd (hf.1 i)).ne'
    · intro m
      obtain ⟨hq,d,_⟩ := Nat.mem_primeFactors.mp m
      obtain ⟨p,rfl⟩ := hf.2.1 i q (hq.mem_primeFactors (d.trans hd) (hf.1 i).ne')
      exact (alloc_mem (underlying_inj S) _ i p).mpr ((h p i).mpr d)
  rw [side,allocated,eq,Nat.prod_primeFactors_of_squarefree hs]

theorem recover_pair (hf : isolated F S) {r s : ι → ℕ} (hr : r ∈ squareTuples F)
    (hs : s ∈ squareTuples F) :
    ∃ f : S → Pick ι, hits F S f ∧ side (underlying S) f false = r ∧ side (underlying S) f true = s := by
  choose f h using fun p : S => recover_prime (underlying S p) (hf.2.2 p)
    (fun i => ((mem_squareTuples hf.1).mp hr i).1) (fun i => ((mem_squareTuples hf.1).mp hs i).1)
  exact ⟨f,fun p => (h p).1,recover_side hf hr false (fun p => (h p).2.1),
    recover_side hf hs true (fun p => (h p).2.2)⟩

open scoped Classical in
theorem sieve_square (hf : isolated F S) (H : (ι → ℝ) → ℝ) (t : ℝ) :
    sieveSum F H t ^ 2 =
      ∑ f : S → Pick ι, if hits F S f then realCoeff H t (side (underlying S) f false) *
        realCoeff H t (side (underlying S) f true) else 0 := by
  rw [sieveSum,sq,sum_mul_sum,← sum_filter,← sum_product']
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
end
end LargeGaps
