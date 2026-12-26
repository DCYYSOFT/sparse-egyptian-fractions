import LargeGaps.FlagFour
import LargeGaps.InnerWeight
namespace LargeGaps.Design
open Finset Lines
open scoped Classical
noncomputable section
variable {h m g N n : ℕ} {L : Lines (Fin h)} {a b δ r : ℝ}
  (D : Design L a b δ) (e : Order h 2) (v : ShortWeight m g r)

def route : Route L (Fin (h-2)) D.w D.c where
  sc := D.screen
  e := ⟨fun k => e (.inl k),fun _ _ h => Sum.inl.inj (e.injective h)⟩
  i := e (.inr 0)
  j := e (.inr 1)
  ne := e.injective.ne (by simp)
  exi _ := e.injective.ne (by simp)
  exj _ := e.injective.ne (by simp)

abbrev Paths (N : ℕ) := ↥(cutoff D.w (N^2)) → Pick (Fin (h-2))

def mass (N : ℕ) (f : D.Paths N) := pairedCoeff (D.part 2) (Real.log N)⁻¹ f

def response (N : ℕ) (f : D.Paths N) (n : ℕ) : ℂ :=
  let u := innerWeight v.v N
  let P := ⌊(N:ℝ)^r⌋₊
  expand_four P ((D.route e).routes f P) u u u u ((D.route e).flag f n)

theorem respond (hn : 1 < N) (np : 0 < n) :
    (L.selected D.w D.c (D.augment e v.v) N n : ℂ) =
      ∑ f : D.Paths N, (D.mass N f : ℂ) * D.response e v N f n := by
  let R := D.route e
  have hp (i : Fin h) : 0 < L.eval n i := Nat.add_pos_left (Nat.mul_pos (L.pos _) np) _
  have eq := (D.screen.restrictTo R.e).selected_eq np hn (by linarith [D.upper] : δ ≤ 2)
    (D.narrow_part 2)
  have aux : L.selected D.w D.c (D.augment e v.v) N n =
      (L.restrictTo R.e).selected D.w D.c (D.part 2) N n *
        (sieveValue N (L.eval n R.i) v.v.f ^ 2 * sieveValue N (L.eval n R.j) v.v.f ^ 2) := by
    rw [selected,selected,D.aug_eq,Fin.prod_univ_two,mul_pow,mul_pow]
    split
    · rfl
    · rw [zero_mul]
  rw [aux,eq,sum_mul,Complex.ofReal_sum]
  apply sum_congr rfl
  intro f _
  unfold response
  dsimp only
  rw [Route.flag_four,inner_sieve v hn (hp _),inner_sieve v hn (hp _)]
  by_cases ok : (D.route e).pass f n
  · rw [ite_eq_left ok]
    change n ≡ D.c [MOD modulus D.w] ∧ hits ((L.restrictTo R.e).eval n) (cutoff D.w (N^2)) f at ok
    rw [ite_eq_left ok]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow]
    rfl
  · rw [ite_eq_right ok]
    change ¬ (n ≡ D.c [MOD modulus D.w] ∧ hits ((L.restrictTo R.e).eval n) (cutoff D.w (N^2)) f) at ok
    rw [ite_eq_right ok,zero_mul,mul_zero,Complex.ofReal_zero]

theorem response_sum (hn : 1 < N) (T : ℕ) (z : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 T, (L.selected D.w D.c (D.augment e v.v) N n : ℂ)*z n) =
    ∑ f : D.Paths N, (D.mass N f : ℂ) * ∑ n ∈ Ioc 0 T, D.response e v N f n*z n := by
  simp_rw [mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro n hn'
  rw [D.respond e v hn (mem_Ioc.mp hn').1,sum_mul]
  simp only [mul_assoc]
end
end LargeGaps.Design
