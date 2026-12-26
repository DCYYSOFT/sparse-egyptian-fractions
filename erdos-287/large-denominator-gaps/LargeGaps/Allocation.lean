import LargeGaps.Choices
import Mathlib.Data.Nat.Squarefree
namespace LargeGaps
open Finset
noncomputable section
variable {ι α : Type*} [Fintype α] [DecidableEq ι]

def pool (v : α → ℕ) (a : α → Option ι) (i : ι) : Finset ℕ :=
  (univ.filter (fun p => a p = some i)).image v

def allocated (v : α → ℕ) (a : α → Option ι) (i : ι) := ∏ p ∈ pool v a i, p

theorem pool_prime {v : α → ℕ} (hp : ∀ p, (v p).Prime) (a : α → Option ι)
    (i : ι) : ∀ q ∈ pool v a i, Nat.Prime q := by
  intro q h
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact hp p

theorem allocated_pos {v : α → ℕ} (hp : ∀ p, (v p).Prime) (a : α → Option ι)
    (i : ι) : 0 < allocated v a i := prod_pos fun q h => (pool_prime hp a i q h).pos

theorem allocated_factors {v : α → ℕ} (hp : ∀ p, (v p).Prime) (a : α → Option ι)
    (i : ι) : (allocated v a i).primeFactors = pool v a i :=
  Nat.primeFactors_prod (pool_prime hp a i)

theorem allocated_sqfree {v : α → ℕ} (hp : ∀ p, (v p).Prime) (a : α → Option ι)
    (i : ι) : Squarefree (allocated v a i) := by
  have h := Nat.squarefree_prod_primeFactors (allocated v a i)
  rw [allocated_factors hp] at h
  exact h

theorem alloc_mem {v : α → ℕ} (hv : Function.Injective v) (a : α → Option ι)
    (i : ι) (p : α) : v p ∈ pool v a i ↔ a p = some i := by
  simp [pool,mem_image,hv.eq_iff]

theorem allocation_unique {v : α → ℕ} (hp : ∀ p, (v p).Prime)
    (hv : Function.Injective v) : Function.Injective (allocated (ι := ι) v) := by
  intro a b h
  funext p
  have eq (i : ι) : a p = some i ↔ b p = some i := by
    rw [← alloc_mem hv,← alloc_mem hv,← allocated_factors hp,← allocated_factors hp,h]
  cases ha : a p with
  | some i => exact ((eq i).mp ha).symm
  | none =>
    cases hb : b p with
    | some i => have u := (eq i).mpr hb; simp [ha] at u
    | none => rfl
end
end LargeGaps
