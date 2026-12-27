import Explicit.Divisors
import Explicit.Harmonic
namespace Explicit.Sieve
open Finset
def ordinary (H : ℕ) := (Ioc H (H^4)).filter Nat.Prime
def extra (H p : ℕ) := ({p} : Finset ℕ).filter (fun q => H^2 < q)
def support (H p : ℕ) (T : Finset ℕ) :=
  (ordinary H ∪ differences T H ∪ extra H p).filter (fun q => 2*H < q ∧ q.Prime)
variable {H p q : ℕ} {T : Finset ℕ}
theorem support_small (h : 2*H < q) (g : q.Prime) (m : q ≤ H^4) :
    q ∈ support H p T := by
  exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by omega,m⟩,g⟩)),h,g⟩

theorem support_extra (h : 2*H < p) (g : p.Prime) (m : H^2 < p) :
    p ∈ support H p T :=
  mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨mem_singleton_self _,m⟩),h,g⟩

theorem support_pair (h : 2*H < q) (g : q.Prime) {a b : ℕ} (u : a ∈ T) (v : b ∈ T)
    (w : b < a) (r : a ≡ b [MOD q]) : q ∈ support H p T := by
  by_cases m : q ≤ H^4
  · exact support_small h g m
  refine mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
    ⟨(a,b),mem_product.mpr ⟨u,v⟩,mem_filter.mpr ⟨?_,lt_of_not_ge m⟩⟩)),h,g⟩
  exact g.mem_primeFactors ((Nat.modEq_iff_dvd' w.le).mp r.symm) (Nat.sub_pos_of_lt w).ne'

theorem extra_card : (extra H p).card ≤ 1 :=
  (card_filter_le _ _).trans_eq (card_singleton _)

theorem support_card (p : ℕ) (h : 1000 ≤ H) (c : T.card ≤ H)
    (b : ∀ n ∈ T, n ≤ 2*H^(54*H)) : (support H p T).card ≤ 2*H^4 := by
  have z : (ordinary H).card ≤ H^4 :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  refine (card_filter_le _ _).trans ((card_union_le _ _).trans
    ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add z
      (differences_bound (by omega) c b))) extra_card).trans ?_))
  have t : 0 < H := by omega
  nlinarith [Nat.mul_le_mul_right (H^3) h,show 0 < H^3 by positivity]
end Explicit.Sieve
