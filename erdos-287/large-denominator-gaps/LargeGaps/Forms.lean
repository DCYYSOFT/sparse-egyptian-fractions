import LargeGaps.Placement
import LargeGaps.Groups
namespace LargeGaps
open Finset

abbrev Edges := Finset (ℕ × ℕ)
def valid (h : ℕ) (E : Edges) := ∀ e ∈ E, 0 < e.1 ∧ e.1 < e.2 ∧ e.2 < h
def inc (i : ℕ) (e : ℕ × ℕ) := e.1 = i ∨ e.2 = i
instance (i : ℕ) (e : ℕ × ℕ) : Decidable (inc i e) := by unfold inc; infer_instance

structure Frame where
  h : ℕ
  Q : ℕ
  b : ℕ → ℕ
  E : Edges
  pat : Pattern h Q b
  small : ∀ p : ℕ, p.Prime → p ≤ h → p ∣ Q
  ok : valid h E

namespace Frame
variable (s : Frame)
def q (e : ℕ × ℕ) := reduced s.Q s.b e.1 e.2
def P := ∏ e ∈ s.E, s.q e
def I (i : ℕ) := ∏ e ∈ s.E with inc i e, s.q e
def O (i : ℕ) := ∏ e ∈ s.E with ¬inc i e, s.q e
def A (i : ℕ) := s.b i * s.O i
def B (i u : ℕ) := (s.b i*u+1)/s.I i
def F (i u n : ℕ) := s.A i*n+s.B i u

theorem qpos (e) (he : e ∈ s.E) : 0 < s.q e := by
  obtain ⟨x,y,z⟩ := s.ok e he
  exact s.pat.reduced_pos x y z.le
theorem Ppos : 0 < s.P := prod_pos s.qpos
theorem Ipos (i) : 0 < s.I i := prod_pos fun e he => s.qpos e (mem_filter.mp he).1
theorem Opos (i) : 0 < s.O i := prod_pos fun e he => s.qpos e (mem_filter.mp he).1
theorem split (i) : s.I i * s.O i = s.P := prod_filter_mul_prod_filter_not _ _ _
theorem bpos {i} (ip : 0 < i) (ih : i < s.h) : 0 < s.b i :=
  Nat.zero_lt_of_lt (s.pat.descending i s.h ip ih le_rfl)
theorem Apos {i} (ip : 0 < i) (ih : i < s.h) : 0 < s.A i :=
  Nat.mul_pos (s.bpos ip ih) (s.Opos i)
theorem strict {i} (ip : 0 < i) (ih : i < s.h) (u) : StrictMono (s.F i u) :=
  fun _ _ ab => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ab (s.Apos ip ih)) _

theorem pairwise : Set.Pairwise s.E (Function.onFun Nat.Coprime s.q) := by
  intro e he f hf ne
  obtain ⟨i,j,h⟩ := s.ok e he
  obtain ⟨k,l,r⟩ := s.ok f hf
  exact s.pat.pairwise i j h.le k l r.le ne

def Root (u : ℕ) := ∀ e ∈ s.E, s.q e ∣ s.b e.1*u+1 ∧ s.q e ∣ s.b e.2*u+1

theorem root : ∃ u < s.P, s.Root u := by
  apply simultaneous_root s.E s.q (fun e => s.b e.1) (fun e => s.b e.2)
    (fun e h => (s.qpos e h).ne') s.pairwise
  · intro e he
    obtain ⟨a,b,c⟩ := s.ok e he
    exact s.pat.endpoint a b c
  · intro e he
    obtain ⟨a,b,c⟩ := s.ok e he
    rw [s.pat.decompose a b c.le]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _) |>.symm

variable {s} {u : ℕ}
theorem Root.integral (r : s.Root u) (i) : s.I i ∣ s.b i*u+1 := by
  apply incident_product _ _ (s.pairwise.mono (filter_subset _ _))
  intro e he
  obtain ⟨h,eq⟩ := mem_filter.mp he
  rcases eq with rfl | rfl
  · exact (r e h).1
  · exact (r e h).2

theorem Root.identity (r : s.Root u) (i n) :
    s.I i * s.F i u n = s.b i*(s.P*n+u)+1 := by
  unfold F A B
  rw [mul_add,Nat.mul_div_cancel' (r.integral i),← s.split i]
  ring

theorem Root.primitive (r : s.Root u) {i} (_ip : 0 < i) (ih : i < s.h) :
    (s.A i).Coprime (s.B i u) := by
  apply LargeGaps.primitive _ s.q (fun e => s.b e.1) (r.integral i)
    (fun e he => (r e (mem_filter.mp he).1).1)
  intro e he p hp hd eq
  obtain ⟨h,notinc⟩ := mem_filter.mp he
  obtain ⟨l,lt,high⟩ := s.ok e h
  obtain ⟨nd,c⟩ := s.pat.prime_collision l lt high.le hp hd
  unfold inc at notinc
  rcases lt_or_ge i e.1 with lo|lo
  · have a := s.pat.avoid i e.1 e.1 e.2 lo (lt.trans high).le lt high.le lo.le p hp nd eq c
    exact lo.ne a.1
  · have a := s.pat.avoid e.1 i e.1 e.2 (by omega) ih.le lt high.le le_rfl p hp nd eq.symm c
    exact notinc (Or.inr a.2.symm)

theorem Root.edge_eq (r : s.Root u) {i j} (he : (i,j) ∈ s.E) (n) :
    s.b i/s.Q^i * (s.I j/s.q (i,j)) * s.F j u n =
    s.b j/s.Q^i * (s.I i/s.q (i,j)) * s.F i u n + 1 := by
  have h : 0 < i ∧ i < j ∧ j < s.h := s.ok _ he
  obtain ⟨ip,ij,jh⟩ := h
  have qp : 0 < s.Q := Nat.zero_lt_of_lt s.pat.large
  exact adjacency (r.identity j n) (r.identity i n)
    (dvd_prod_of_mem s.q (mem_filter.mpr ⟨he,Or.inr rfl⟩))
    (dvd_prod_of_mem s.q (mem_filter.mpr ⟨he,Or.inl rfl⟩))
    (s.pat.power_dvd ij.le jh.le) (s.pat.power_dvd le_rfl (ij.trans jh).le)
    (s.pat.decompose ip ij jh.le) (Nat.mul_pos (pow_pos qp _) (s.qpos _ he))
end Frame
end LargeGaps
