import Explicit.Parameters
namespace Explicit.Mark
set_option maxRecDepth 8192
open Finset
noncomputable section
open scoped Classical
def count (N F : ℕ) (i : Entry) :=
  (F.primeFactors.filter fun q => lower i < coord N q ∧ coord N q ≤ upper i).card
def marks (N F : ℕ) (i : Entry) : ℝ := if i.val < 5 then 1 else count N F i
def U (j N F : ℕ) (i : Entry) :=
  if rough N F then marks N F i * sieve j N F (s i) * sieve j N F (z i) else 0

theorem no_mark {N F : ℕ} (p : F.Prime) (v : 1/2 < coord N F) (i : Entry) :
    marks N F i = primeValue i := by
  have e : count N F i = 0 := by
    have b := (supported i).2.2.2
    rw [count,p.primeFactors]
    simp [b.trans v]
  simp [marks,e,primeValue]

theorem at_prime {j N F : ℕ} (m : 0 < j) (p : F.Prime) (v : 1/2 < coord N F)
    (h : rough N F) (i : Entry) : U j N F i = primeValue i := by
  obtain ⟨a,b,c,_⟩ := supported i
  rw [U,ite_eq_left h,no_mark p v,prime_value m p (a.trans_le b) (c.trans v).le,
    prime_value m p a (b.trans (c.trans v).le),mul_one,mul_one]
end
end Explicit.Mark
