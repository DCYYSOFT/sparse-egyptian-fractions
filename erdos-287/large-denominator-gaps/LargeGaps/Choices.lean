import LargeGaps.RawBound
namespace LargeGaps
open Finset
noncomputable section
variable {ι : Type*} {w : ℕ}

abbrev Pick (ι : Type*) := Option (ι × Fin 3)

def mark (b : Bool) : Pick ι → Option ι
  | none => none
  | some (i,j) => if j = (if b then 0 else 1) then none else some i

def wavePiece (p : ℕ) (t : ℝ) (x : ι → ℂ) : Option ι → ℂ
  | none => 1
  | some i => -pWave p (x i) t

def cost (p : ℕ) (e : ℝ) : Pick ι → ℂ
  | none => 1
  | some _ => ((1/(p:ℝ):ℝ):ℂ)/(1-(e:ℂ)*((1/(p:ℝ):ℝ):ℂ))

def entry (e : ℝ) (x y : ι → ℂ) (t : ℝ) (p : ℕ) (j : Pick ι) :=
  cost p e j * wavePiece p t x (mark false j) * wavePiece p t y (mark true j)

variable [Fintype ι]

theorem local_choices (e : ℝ) (x y : ι → ℂ) (t : ℝ) (p : ℕ) :
    raw univ e x y t p = ∑ j, entry e x y t p j := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,raw]
  congr 1
  · simp [entry,cost,wavePiece,mark]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp [localU,linear,entry,cost,wavePiece,mark]
  ring

theorem all_choices (e : ℝ) (x y : ι → ℂ) (t : ℝ) (S : Finset (Above w)) :
    ∏ p ∈ S, raw univ e x y t p.val =
      ∑ f : S → Pick ι, (∏ p : S, cost p.val.val e (f p)) *
        (∏ p : S, wavePiece p.val.val t x (mark false (f p))) *
        (∏ p : S, wavePiece p.val.val t y (mark true (f p))) := by
  classical
  rw [prod_subtype S (p := fun p => p ∈ S) (fun _ => Iff.rfl)]
  simp_rw [local_choices]
  rw [Fintype.prod_sum]
  simp only [entry,prod_mul_distrib]
end
end LargeGaps
