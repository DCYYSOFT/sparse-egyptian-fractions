import LargeGaps.PrimitiveChar
namespace LargeGaps.PrimitiveChar
open Finset DirichletCharacter
open scoped ComplexConjugate
noncomputable section
variable {I : Finset PrimitiveChar} {R : ℕ}

theorem count_level (I : Finset PrimitiveChar) (q : ℕ) (p : 0 < q) :
    (I.filter (fun x => x.q = q)).card ≤ q := by
  have : NeZero q := ⟨p.ne'⟩
  let J := I.filter (fun x => x.q = q)
  have d (x : J) : x.val.q ∣ q := dvd_of_eq (mem_filter.mp x.property).2
  let f : J → DirichletCharacter ℂ q := fun x => changeLevel (d x) x.val.χ
  have i : Function.Injective f := fun x y h => Subtype.ext (lift_unique _ _ (d x) (d y) h)
  have u := Nat.card_le_card_of_injective f i
  rw [card_eq_totient_of_hasEnoughRootsOfUnity,Nat.card_eq_fintype_card,Fintype.card_coe] at u
  exact u.trans (Nat.totient_le q)

theorem count (h : ∀ x ∈ I, x.q ≤ R) : I.card ≤ R^2 := by
  have e := sum_fiberwise_of_maps_to (s := I) (g := PrimitiveChar.q) (t := Ioc 0 R)
    (fun x hx => mem_Ioc.mpr ⟨x.pos,h x hx⟩) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [← e]
  apply (sum_le_sum (g := fun _ => R) (fun q hq =>
    (count_level I q (mem_Ioc.mp hq).1).trans (mem_Ioc.mp hq).2)).trans
  simp [sq]

theorem pair_sum (x y : PrimitiveChar) (ne : x ≠ y) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b, x.val n * conj (y.val n)‖ ≤ 2*(x.q:ℝ)*y.q := by
  have : NeZero (x.q*y.q) := ⟨(Nat.mul_pos x.pos y.pos).ne'⟩
  simpa only [cross_val,Nat.cast_mul,mul_assoc] using char_interval (x.cross_ne y ne) a b

theorem char_sieve (h : ∀ x ∈ I, x.q ≤ R) (a b : ℕ) (z : ℕ → ℂ) :
    (∑ x ∈ I, ‖∑ n ∈ Ioc a b, z n * x.val n‖^2) ≤
      (b+2*(R:ℝ)^4)*(∑ n ∈ Ioc a b, ‖z n‖^2) := by
  have diag (x : PrimitiveChar) (_ : x ∈ I) :
      ‖gramEntry (Ioc a b) (fun _ => 1) val x x‖ ≤ (b:ℝ) := by
    simp only [gramEntry,Complex.ofReal_one,one_mul]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun n _ => by
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (x.bound _)).trans (x.bound _))).trans
    simp
  have off (x : PrimitiveChar) (hx : x ∈ I) (y : PrimitiveChar) (hy : y ∈ I) (ne : x ≠ y) :
      ‖gramEntry (Ioc a b) (fun _ => 1) val x y‖ ≤ 2*(R:ℝ)^2 := by
    simp only [gramEntry,Complex.ofReal_one,one_mul]
    apply (pair_sum x y ne a b).trans
    rw [sq,← mul_assoc]
    gcongr
    · exact h _ hx
    · exact h _ hy
  have u := weighted_bessel I (Ioc a b) (fun _ => 1) val (by positivity) (by positivity)
    (fun _ _ => zero_le_one) diag off z
  simp only [Complex.ofReal_one,one_mul] at u
  apply u.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  have c : (I.card:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast count h
  nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg (R:ℝ))]
end
end LargeGaps.PrimitiveChar
