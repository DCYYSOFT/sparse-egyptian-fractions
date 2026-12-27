import Explicit.LayerCount
namespace Explicit.Products.Mesh
open Real Finset
noncomputable section
variable {d n N : ℕ} (g : Mesh)

def sample {d : ℕ} (x : Fin d → g.cells) (i : Fin d) := g.right (x i).val

theorem order_box (v : 0 < log N) (x : Fin d → g.cells) (s : Squarefree n)
    (e : coeff (g.box N x) n ≠ 0) :
    ∃ f : Fin d → ℕ, Function.Injective f ∧ univ.image f = n.primeFactors ∧
      ∀ i, g.sample x i = g.snap (coord N (f i)) := by
  classical
  induction d generalizing n with
  | zero =>
    simp [box,coeff,ArithmeticFunction.one_apply] at e
    subst n
    exact ⟨Fin.elim0, fun i => Fin.elim0 i,by simp,fun i => Fin.elim0 i⟩
  | succ d ih =>
    rw [box,List.ofFn_succ,coeff_cons] at e
    obtain ⟨p,t,u⟩ := exists_ne_zero_of_sum_ne_zero e
    obtain ⟨a,b⟩ := mem_filter.mp t
    obtain ⟨r,h,y⟩ := factor_remove s a
    obtain ⟨f,i,j,k⟩ := ih (fun z => x z.succ) r u
    let F : Fin (d+1) → ℕ := Fin.cons p f
    refine ⟨F,Fin.cons_injective_iff.mpr ⟨?_,i⟩,?_,?_⟩
    · rintro ⟨z,rfl⟩
      exact h (j ▸ mem_image.mpr ⟨z,mem_univ _,rfl⟩)
    · rw [y,← j]
      ext q
      simp only [mem_image,mem_univ,true_and,mem_insert]
      constructor
      · rintro ⟨z,rfl⟩
        cases z using Fin.cases with
        | zero => exact Or.inl rfl
        | succ z => exact Or.inr ⟨z,by simp [F]⟩
      · rintro (rfl|⟨z,rfl⟩)
        · exact ⟨0,rfl⟩
        · exact ⟨z.succ,by simp [F]⟩
    · intro z
      cases z using Fin.cases with
      | zero =>
        have w := (g.select_cell v (Nat.prime_of_mem_primeFactors a) (x 0)).mp b
        simp only [sample,snap,F,Fin.cons_zero,w]
      | succ z => simpa [F,sample] using k z
end
end Explicit.Products.Mesh
