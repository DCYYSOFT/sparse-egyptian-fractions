import LargeGaps.Sample
namespace LargeGaps
open Finset
variable {ι : Type*} {w : ℕ} {S : Finset (Above w)}

theorem joint_mem (f : S → Pick ι) (p : S) :
    underlying S p ∈ (jointMod (underlying S) f).primeFactors ↔ f p ≠ none := by
  rw [joint_factors (underlying_prime S) (underlying_inj S)]
  simp [mem_image,(underlying_inj S).eq_iff,active]

theorem fiber_count [Fintype ι] (S : Finset (Above w)) (m : ℕ) :
    (univ.filter (fun f : S → Pick ι => jointMod (underlying S) f = m)).card ≤
      (Fintype.card ι * 3 + 1)^m.primeFactors.card := by
  classical
  let E := fun (f : S → Pick ι) (q : m.primeFactors) => pad (underlying S) f q.val
  have h : (univ.filter (fun f : S → Pick ι => jointMod (underlying S) f = m)).card ≤
      (univ : Finset (m.primeFactors → Pick ι)).card := by
    apply card_le_card_of_injOn E (fun _ _ => mem_univ _)
    intro f hf g hg he
    funext p
    by_cases b : underlying S p ∈ m.primeFactors
    · have u := congrFun he ⟨underlying S p,b⟩
      simpa only [E,pad_on (underlying_inj S)] using u
    · have z (k : S → Pick ι) (hk : jointMod (underlying S) k = m) : k p = none :=
        Classical.byContradiction fun e => b (hk ▸ (joint_mem k p).mpr e)
      exact (z f (mem_filter.mp hf).2).trans (z g (mem_filter.mp hg).2).symm
  simpa [Pick,Fintype.card_fun] using h

variable [DecidableEq ι] [Fintype ι]
theorem joint_dvd (f : S → Pick ι) :
    jointMod (underlying S) f ∣ (∏ i, side (underlying S) f false i) *
      ∏ i, side (underlying S) f true i := by
  let v := underlying S
  have hp (b : Bool) : 0 < ∏ i, side v f b i :=
    prod_pos (fun _ _ => allocated_pos (underlying_prime S) _ _)
  have nz := (Nat.mul_pos (hp false) (hp true)).ne'
  have eq : (∏ p ∈ (jointMod v f).primeFactors, p) = jointMod v f := by
    rw [joint_factors (underlying_prime S) (underlying_inj S),prod_image (underlying_inj S).injOn]
    rfl
  change jointMod v f ∣ _
  rw [← eq,Nat.prod_primeFactors_dvd_iff nz,joint_factors (underlying_prime S) (underlying_inj S)]
  intro q hq
  obtain ⟨p,h,rfl⟩ := mem_image.mp hq
  have a : ∃ b i, mark b (f p) = some i := by
    obtain ⟨⟨i,j⟩,e⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp h).2
    rw [e]
    by_cases u : j = 1
    · exact ⟨true,i,by simp [mark,u]⟩
    · exact ⟨false,i,by simp [mark,u]⟩
  obtain ⟨d,k,t⟩ := a
  have dv : v p ∣ ∏ j, side v f d j :=
    (show v p ∣ side v f d k from dvd_prod_of_mem id
      ((alloc_mem (underlying_inj S) (fun q => mark d (f q)) k p).mpr t)).trans
      (dvd_prod_of_mem _ (mem_univ k))
  apply (underlying_prime S p).mem_primeFactors _ nz
  cases d
  · exact dvd_mul_of_dvd_left dv _
  · exact dvd_mul_of_dvd_right dv _
end LargeGaps
