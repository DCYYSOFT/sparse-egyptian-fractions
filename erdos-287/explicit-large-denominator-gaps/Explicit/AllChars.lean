import Explicit.E1Prime
namespace Explicit.Distribution
open LargeGaps Real Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {N p q r n : ℕ}

def principal : PrimitiveChar := ⟨1,by decide,1,DirichletCharacter.conductor_one⟩
theorem principal_val (n : ℕ) : principal.val n = 1 :=
  by change (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1;exact MulChar.one_apply (isUnit_of_subsingleton _)

def family (N p : ℕ) := (charList ((maxLevel N)^200)).filter fun x => p.Coprime x.q
def full (N p : ℕ) := insert principal (family N p)

theorem family_mem {x : PrimitiveChar} (v : x ∈ family N p) :
    p.Coprime x.q ∧ x.χ ≠ 1 ∧ x.q ≤ maxLevel N := by
  obtain ⟨i,c⟩ := mem_filter.mp v
  obtain ⟨e,d⟩ := (charList_mem x).mp i
  exact ⟨c,d,le_of_not_gt fun h => e.not_gt (Nat.pow_lt_pow_left h (by decide))⟩

theorem principal_out (N p : ℕ) : principal ∉ family N p :=
  fun t => (family_mem t).2.1 rfl

theorem full_orth (u : q ≤ maxLevel N) (c : p.Coprime q) (a : r.Coprime q)
    (b : n.Coprime q) [NeZero q] :
    (if n ≡ r [MOD q] then (q.totient:ℂ) else 0) =
      ∑ x ∈ full N p, if x.q ∣ q then conj (x.val r)*x.val n else 0 := by
  rw [orthogonal_ap (Nat.pow_le_pow_left u 200) a b,full,sum_insert (principal_out N p),
    principal_val,principal_val,map_one,one_mul,ite_eq_left (show principal.q ∣ q from one_dvd _)]
  congr 1
  rw [family,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases t : x.q ∣ q
  · rw [ite_eq_left (c.of_dvd_right t)]
  · simp [t]
end
end Explicit.Distribution
