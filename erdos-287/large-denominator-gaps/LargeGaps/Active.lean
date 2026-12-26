import LargeGaps.Allocation
namespace LargeGaps
open Finset
noncomputable section
variable {ι α : Type*} [Fintype α]

def active (f : α → Pick ι) := univ.filter (fun p => f p ≠ none)
def jointMod (v : α → ℕ) (f : α → Pick ι) := ∏ p ∈ active f, v p

theorem joint_pos {v : α → ℕ} (hp : ∀ p, (v p).Prime) (f : α → Pick ι) :
    0 < jointMod v f := prod_pos (fun p _ => (hp p).pos)

theorem joint_factors {v : α → ℕ} (hp : ∀ p, (v p).Prime) (hv : Function.Injective v)
    (f : α → Pick ι) : (jointMod v f).primeFactors = (active f).image v := by
  have e : jointMod v f = ∏ q ∈ (active f).image v, q := by rw [prod_image hv.injOn]; rfl
  rw [e]
  apply Nat.primeFactors_prod
  intro q h
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact hp p

theorem joint_totient {v : α → ℕ} (hp : ∀ p, (v p).Prime) (hv : Function.Injective v)
    (f : α → Pick ι) :
    ((jointMod v f).totient:ℂ) = ∏ p ∈ active f, ((v p:ℂ)-1) := by
  have u := congrArg (fun x : ℚ => (x:ℂ)) (Nat.totient_eq_mul_prod_factors (jointMod v f))
  rw [joint_factors hp hv,prod_image hv.injOn] at u
  unfold jointMod at *
  push_cast at u
  rw [u,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  have h : (v p:ℂ) ≠ 0 := by exact_mod_cast (hp p).ne_zero
  field_simp

theorem cost_product {v : α → ℕ} (hp : ∀ p, (v p).Prime) (f : α → Pick ι) (e : ℝ) :
    ∏ p, cost (v p) e (f p) = (∏ p ∈ active f, ((v p:ℂ)-e))⁻¹ := by
  rw [← prod_inv_distrib,active,prod_filter]
  apply prod_congr rfl
  intro p _
  have h : (v p:ℂ) ≠ 0 := by exact_mod_cast (hp p).ne_zero
  cases f p with
  | none => simp [cost]
  | some j =>
    simp only [cost,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,
      ne_eq,reduceCtorEq,not_false_eq_true,ite_true]
    have a : 1 - (e:ℂ)*(1/(v p:ℂ)) = ((v p:ℂ)-e)/(v p:ℂ) := by field_simp
    rw [a,div_div_div_cancel_right₀ h,one_div]
end
end LargeGaps
