import LargeGaps.AuxWeight
import LargeGaps.LogScale
namespace LargeGaps
open Finset MeasureTheory
noncomputable section
variable {ι κ η α : Type*} [Fintype ι] [Fintype κ] [Fintype η]

def extra (e : ι ⊕ κ ≃ η) (f : α → ι → SmoothLine) (v : SmoothLine) (p : α) (j : η) :=
  Sum.elim (f p) (fun _ => v) (e.symm j)

theorem extra_value (e : ι ⊕ κ ≃ η) (S : Finset α) (f : α → ι → SmoothLine)
    (v : SmoothLine) (x : η → ℝ) :
    tensorSum S (extra e f v) x =
      tensorSum S f (fun i => x (e (.inl i))) * ∏ j, v.f (x (e (.inr j))) := by
  unfold tensorSum
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [← e.prod_comp (fun j => (extra e f v p j).f (x j)),Fintype.prod_sum_type]
  simp [extra]

theorem extra_mixed (e : ι ⊕ κ ≃ η) (S : Finset α) (f : α → ι → SmoothLine)
    (v : SmoothLine) (x : η → ℝ) :
    mixedSum S (extra e f v) x =
      mixedSum S f (fun i => x (e (.inl i))) * ∏ j, deriv v.f (x (e (.inr j))) := by
  unfold mixedSum
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [← e.prod_comp (fun j => deriv (extra e f v p j).f (x j)),Fintype.prod_sum_type]
  simp [extra]

theorem extra_narrow (e : ι ⊕ κ ≃ η) {S : Finset α} {f : α → ι → SmoothLine}
    {s r : ℝ} (h : narrow (tensorSum S f) s) (v : SmoothLine)
    (hv : ∀ x, r ≤ x → v.f x = 0) :
    narrow (tensorSum S (extra e f v)) (s+Fintype.card κ*r) := by
  intro x hx hn
  rw [extra_value] at hn
  rw [← e.sum_comp x,Fintype.sum_sum_type]
  apply add_le_add (h _ (fun i => hx _) (left_ne_zero_of_mul hn))
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j _
  exact le_of_not_ge fun a => (prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) j (mem_univ j)) (hv _ a)

theorem split_integral (e : ι ⊕ κ ≃ η) (F : (ι → ℝ) → ℝ) (G : (κ → ℝ) → ℝ) :
    (∫ x, F (fun i => x (e (.inl i))) * G (fun j => x (e (.inr j))) ∂orthant η) =
      (∫ x, F x ∂orthant ι) * ∫ y, G y ∂orthant κ := by
  unfold orthant
  rw [← (measurePreserving_piCongrLeft (α := fun _ => ℝ)
    (fun _ => volume.restrict (Set.Ioi (0:ℝ))) e).integral_comp']
  simp only [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  rw [← integral_prod_mul,← (measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ κ => ℝ)
    (fun _ => volume.restrict (Set.Ioi (0:ℝ)))).integral_comp']
  rfl

theorem extra_energy (e : ι ⊕ κ ≃ η) (S : Finset α) (f : α → ι → SmoothLine)
    (v : SmoothLine) :
    (∫ x, mixedSum S (extra e f v) x ^ 2 ∂orthant η) =
      (∫ x, mixedSum S f x ^ 2 ∂orthant ι) * lineEnergy v ^ Fintype.card κ := by
  simp_rw [extra_mixed,mul_pow,← prod_pow]
  rw [split_integral e (fun x => mixedSum S f x ^ 2) (fun y => ∏ j, deriv v.f (y j) ^ 2)]
  congr 1
  unfold orthant
  rw [integral_fintype_prod_eq_prod (E := fun _ : κ => ℝ)
    (fun _ x => deriv v.f x ^ 2),prod_const,card_univ]
  rfl
end
end LargeGaps
