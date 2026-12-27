import Explicit.Residue
namespace Explicit.Sieve
open Finset
noncomputable section
variable {R : ℕ → Finset ℕ} {l u d p H : ℕ} {S : Finset ℕ}

theorem joint_count (h : l ≤ u) (hd : 0 < d) (v : ℕ)
    (hp : ∀ i ∈ S, i.Prime) (hc : ∀ i ∈ S, d.Coprime i)
    (b : ∀ i ∈ S, (R i).card ≤ H) :
    |(∑ n ∈ Ioc l u, hit d v n * ∏ i ∈ S, events R n i) -
      ((u:ℝ)-l)/d * (∏ i ∈ S, density R i)| ≤ (H:ℝ)^S.card := by
  induction S using Finset.induction_on generalizing d v with
  | empty => simpa using hit_count hd h v
  | @insert p S m ih =>
    have g := hc p (mem_insert_self _ _)
    have pr := hp p (mem_insert_self _ _)
    have r (i : ℕ) (n : i ∈ S) := hp i (mem_insert_of_mem n)
    have t (i : ℕ) (n : i ∈ S) : (d*p).Coprime i :=
      (hc i (mem_insert_of_mem n)).mul_left ((Nat.coprime_primes pr (r i n)).mpr
        (by rintro rfl;contradiction))
    let Z := fun a => ∑ n ∈ Ioc l u, hit (d*p) (Nat.chineseRemainder g v a) n *
      ∏ i ∈ S, events R n i
    let A := ((u:ℝ)-l)/(↑(d*p:ℕ):ℝ)*(∏ i ∈ S, density R i)
    have step (a : ℕ) (_ : a ∈ R p) : |Z a - A| ≤ (H:ℝ)^S.card :=
      ih (Nat.mul_pos hd pr.pos) _ r t (fun i n => b i (mem_insert_of_mem n))
    have eq : (∑ n ∈ Ioc l u, hit d v n * ∏ i ∈ insert p S, events R n i) =
        ∑ a ∈ R p, Z a := by
      unfold Z
      rw [sum_comm (s := R p)]
      apply sum_congr rfl
      intro n _
      rw [prod_insert m,← mul_assoc,← sum_mul]
      simp only [events,mul_sum,hit_crt g]
    have eq' : ((u:ℝ)-l)/d * (∏ i ∈ insert p S, density R i) = ∑ _a ∈ R p, A := by
      rw [prod_insert m,sum_const,nsmul_eq_mul]
      unfold A density
      rw [Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [eq,eq',← sum_sub_distrib,card_insert_of_notMem m,pow_succ']
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum step).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b p (mem_insert_self _ _))) (by positivity)
end
end Explicit.Sieve
