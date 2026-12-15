import Template
import Endpoint
import Occupancy
import Extrema
open Finset Real
namespace E287

def scale (k a : ℕ) := 10^6*k^3*a^2
theorem template_to_scale {k a width o S : ℕ} {f : ℕ → ℕ}
    (par : Params k a) (ht : ShortTemplate k a width o f S) :
    100 ≤ scale k a ∧ k ≤ scale k a ∧ f (k-1) < 2^(scale k a) ∧
      (range k).lcm f ≤ 2^((scale k a)^2) := by
  have hk := par.hk
  have ha := par.ha
  have h : k ≤ scale k a := calc
    k ≤ k^3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 3)
    _ ≤ scale k a := by
      have : 1 ≤ a^2 := Nat.one_le_pow 2 a (by omega)
      unfold scale
      nlinarith [Nat.mul_le_mul_left (k^3) this]
  have b : budget k a ≤ scale k a := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  refine ⟨hk.trans h,h, (ht.2.2.1 (k-1) (by omega)).2.2.trans_le (Nat.pow_le_pow_right
    (by decide) b), ht.2.2.2.2.2.2.le.trans ?_⟩
  rw [pow_two (scale k a)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul h b)

/-- Combine the actual template size with both endpoints, for every permissible slope. -/
theorem template_endpoint {k a width o S M : ℕ} {f : ℕ → ℕ}
    (par : Params k a) (ht : ShortTemplate k a width o f S)
    (hm : tower (scale k a) ≤ M) (A W c : ℝ)
    (ha : 1 ≤ A) (ad : A ≤ (((range k).lcm f : ℕ) : ℝ)) (hw : 1 ≤ W)
    (bw : W ≤ (((range k).lcm f : ℕ) : ℝ)*((2:ℝ)^(2*scale k a))^(2^(2*scale k a) : ℕ))
    (lc : 6997/1000 ≤ c) (uc : c ≤ 6999/1000) :
    let N := (S:ℝ)*M/(((range k).lcm f : ℕ) : ℝ)
    let x := 1+c*A*N
    let L := log M
    let F := A*W
    L/2 ≤ log N ∧ log N ≤ L ∧ L/2 ≤ log x ∧ log x ≤ 2*L ∧
    (2:ℝ)^(4096*scale k a-3) ≤ log x/2 ∧
    2^(scale k a+4)*log (10^100*F*k*(2+log x/2)) ≤ exp (log (log x/2)/1000) := by
  obtain ⟨hp,hk,_,bd⟩ := template_to_scale par ht
  have hs : 1 ≤ S := ht.1
  have sd : S ≤ (range k).lcm f := ht.2.1.trans ht.2.2.2.2.1
  exact endpoint_scale hp hk (by have := par.hk; omega) hm (by exact_mod_cast hs)
    (by exact_mod_cast sd) (by exact_mod_cast bd) ha ad hw bw lc uc

def core (n : ℕ) : Prop :=
  let k : ℕ := 26*2^n
  let a : ℕ := n+5
  let h := (99/100:ℝ)*(131/250000)/(k*log k)
  Params k a ∧ 2^(a-1) < k ∧ k ≤ 2^a ∧
  (∀ o, primeChoice k o → ∃ f S, ShortTemplate k a (2^n) o f S) ∧
  120450/100 < k*h*(log k)^2/(1-1/(k:ℝ)) ∧
  (198/log k)^2 < 7272/10^12 ∧ 4*k*h < (5/1000)*(131/250000) ∧
  ∀ M, tower (scale k a) ≤ M →
    (2:ℝ)^(4096*scale k a-1) ≤ log M ∧ 2000*(scale k a:ℝ) ≤ log (log M)

theorem core_family (n : ℕ) (hn : 3350000 ≤ n) : core n := by
  let k : ℕ := 26*2^n
  let a : ℕ := n+5
  have ha : 100 ≤ a := by unfold a; omega
  have low : 2^(a-1) < k := by
    unfold a k
    rw [show n+5-1 = n+4 by omega,pow_add,mul_comm 26]
    exact Nat.mul_lt_mul_of_pos_left (by decide) Nat.one_le_two_pow
  have high : k ≤ 2^a := by
    unfold a k
    rw [pow_add,mul_comm 26]
    exact Nat.mul_le_mul_left _ (by decide)
  have par := params_of_bits ha low high
  have hh : (1:ℝ) < k := by exact_mod_cast (show 1 < k by have := par.hk; omega)
  have r := tensor_checks hh (log_forms hn rfl)
  refine ⟨par,low,high,fun o po => short_template (G:=26) par Nat.one_le_two_pow
    (by decide) (by decide) rfl po,r.1,r.2.1,r.2.2,fun M hm => tower_margin ?_ hm⟩
  have hk := par.hk
  change 100 ≤ scale k a
  unfold scale
  have h1 := Nat.one_le_pow 3 k (by omega)
  have h2 := Nat.one_le_pow 2 a (by omega)
  nlinarith [Nat.mul_le_mul h1 h2]

/-- Exact chosen exponent. No evaluation of the enormous tower is required. -/
theorem chosen : core 3350000 := core_family 3350000 (le_refl _)

end E287
