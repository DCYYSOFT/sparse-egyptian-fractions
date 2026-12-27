import Explicit.Events
namespace Explicit.Sieve
open Finset
noncomputable section
variable {T : Finset ℕ} {H p l u d : ℕ}

theorem survivor (p v : ℕ) (h : 10000 ≤ H) (g : 1000 ≤ Real.log H)
    (c : T.card ≤ H) (b : ∀ n ∈ T, n ≤ 2*H^(54*H))
    (hd : 0 < d) (hc : ∀ i ∈ support H p T, d.Coprime i)
    (a : l ≤ u) (r : (H:ℝ)^(52*H) ≤ ((u:ℝ)-l)/d) :
    ∃ n ∈ Ioc l u, n ≡ v [MOD d] ∧ n ∉ T ∧
      ∀ q ∈ support H p T, ∀ m ∈ T, ¬ n ≡ m [MOD q] := by
  let W := (Ioc l u).filter fun n => n ≡ v [MOD d]
  let J := support H p T
  have pr (i : ℕ) (m : i ∈ J) := (mem_filter.mp m).2.2
  have localCount (S : Finset ℕ) (m : S ⊆ J) :
      |(∑ n ∈ W, ∏ i ∈ S, events (banned T) n i) -
      ((u:ℝ)-l)/d * (∏ i ∈ S, density (banned T) i)| ≤ (H:ℝ)^S.card := by
    have t := joint_count (R := banned T) a hd v (fun i (z : i ∈ S) => pr i (m z))
      (fun i z => hc i (m z)) (H := H) (fun _ _ => card_image_le.trans c)
    simpa only [hit,ite_mul,one_mul,zero_mul,← sum_filter,W] using t
  have t := many h (support_card p (by omega) c b) r
    (fun n _ i m => event_bound (pr i m).pos T n)
    (fun _ m => density_bound m c) (total_density p (by omega) g c b) localCount
  by_contra bad
  apply t.not_ge
  have s : ∑ n ∈ W, (if n ∈ T then (1:ℝ) else 0) ≤ H := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ((card_le_card (show W.filter (fun n => n ∈ T) ⊆ T from
      fun _ m => (mem_filter.mp m).2)).trans c)
  refine le_trans (sum_le_sum ?_) s
  intro n m
  split
  next =>
    conv_rhs => rw [← prod_const_one (s := J)]
    exact prod_le_prod₀ (fun i mi => sub_nonneg.mpr (event_bound (pr i mi).pos T n).2)
      fun i mi => sub_le_self _ (event_bound (pr i mi).pos T n).1
  next mn =>
    have z : ¬∀ q ∈ J, ∀ y ∈ T, ¬ n ≡ y [MOD q] :=
      fun f => bad ⟨n,(mem_filter.mp m).1,(mem_filter.mp m).2,mn,f⟩
    push Not at z
    obtain ⟨q,mq,y,my,e⟩ := z
    have u : n%q ∈ banned T q := mem_image.mpr ⟨y,my,e.symm⟩
    exact le_of_eq (prod_eq_zero mq (by rw [event_value (pr q mq).pos,ite_eq_left u,sub_self]))
end
end Explicit.Sieve
