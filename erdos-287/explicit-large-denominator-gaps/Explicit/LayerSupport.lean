import Explicit.BoxTest
namespace Explicit.Products
open Real Finset
noncomputable section
set_option maxRecDepth 8192
variable {n N d : ℕ}

theorem layer_accept (e : coeff (layers N d) n ≠ 0) :
    ∀ q ∈ n.primeFactors, accepts (full.window N) q := by
  classical
  induction d generalizing n with
  | zero =>
    simp [layers,coeff,ArithmeticFunction.one_apply] at e
    subst n
    simp
  | succ d ih =>
    rw [layers,List.replicate_succ,coeff_cons] at e
    obtain ⟨p,i,j⟩ := exists_ne_zero_of_sum_ne_zero e
    obtain ⟨t,h⟩ := mem_filter.mp i
    obtain ⟨a,b,c⟩ := Nat.mem_primeFactors.mp t
    have m := Nat.mul_div_cancel' b
    have k := mul_ne_zero_iff.mp (m.symm ▸ c : p*(n/p) ≠ 0)
    have g : n.primeFactors = {p} ∪ (n/p).primeFactors :=
      (congrArg Nat.primeFactors m.symm).trans (by rw [Nat.primeFactors_mul k.1 k.2,a.primeFactors])
    rw [g,singleton_union]
    intro q z
    rcases mem_insert.mp z with rfl|u
    · exact h
    · exact ih j q u

theorem layer_rough (v : 0 < log N) (e : coeff (layers N d) n ≠ 0) : rough N n := by
  intro q i
  have t := layer_accept e q i
  exact ((point_coord v t.1 full.a full.b).mpr t.2).1

theorem box_le (g : Mesh) (v : 0 < log N) (x : Fin d → g.cells) :
    coeff (g.box N x) n ≤ coeff (layers N d) n := by
  rw [← g.box_sum v]
  exact single_le_sum (f := fun x : Fin d → g.cells => coeff (g.box N x) n)
    (fun _ _ => coeff_nn _ _) (mem_univ x)

theorem box_rough (g : Mesh) (v : 0 < log N) (x : Fin d → g.cells)
    (e : coeff (g.box N x) n ≠ 0) : rough N n :=
  layer_rough v (ne_of_gt ((lt_of_le_of_ne (coeff_nn _ _) e.symm).trans_le (box_le g v x)))
end
end Explicit.Products
