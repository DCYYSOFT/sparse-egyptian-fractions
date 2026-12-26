import LargeGaps.Layout
import LargeGaps.Admissible
import LargeGaps.Extraction
namespace LargeGaps.Frame
open Finset
variable {s : Frame} {u : ℕ}

def Out (s : Frame) (u : ℕ) (e : ℕ × ℕ) (n : ℕ) :=
  s.b e.2 / s.Q^e.1 * (s.I e.1 / s.q e) * s.F e.1 u n

theorem Root.product (r : s.Root u) {i j : ℕ} (he : (i,j) ∈ s.E) (n) :
    (s.b i - s.b j) * s.Out u (i,j) n = s.b j * (s.b i*(s.P*n+u)+1) := by
  have h : 0 < i ∧ i < j ∧ j < s.h := s.ok _ he
  obtain ⟨ip,ij,jh⟩ := h
  have gap : s.b i - s.b j = s.Q^i * s.q (i,j) := by
    rw [s.pat.decompose ip ij jh.le, Nat.add_sub_cancel_left]; rfl
  have di : s.q (i,j) ∣ s.I i := dvd_prod_of_mem s.q (mem_filter.mpr ⟨he,Or.inl rfl⟩)
  rw [gap, ← r.identity i n]
  change _ * (s.b j / s.Q^i * (s.I i / s.q (i,j)) * s.F i u n) = _
  calc
    _ = (s.Q^i * (s.b j / s.Q^i)) * ((s.q (i,j) * (s.I i / s.q (i,j))) * s.F i u n) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' (s.pat.power_dvd ij.le jh.le),Nat.mul_div_cancel' di]

theorem Root.increasing (r : s.Root u) {e} (he : e ∈ s.E) :
    StrictMono (s.Out u e) := by
  obtain ⟨i,j⟩ := e
  have h : 0 < i ∧ i < j ∧ j < s.h := s.ok _ he
  obtain ⟨ip,ij,jh⟩ := h
  intro n m nm
  have step := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left nm s.Ppos) u) (s.bpos ip (ij.trans jh))) 1)
    (s.bpos (ip.trans ij) jh)
  rw [← r.product he n,← r.product he m] at step
  exact Nat.lt_of_mul_lt_mul_left step

theorem Root.scaling (r : s.Root u) {i j : ℕ} (he : (i,j) ∈ s.E) (n K : ℕ) :
    sep s K i j * s.Out u (i,j) n =
    (K:ℝ)*(s.P*(n:ℝ)+u) + (K:ℝ)/s.b i := by
  have h : 0 < i ∧ i < j ∧ j < s.h := s.ok _ he
  obtain ⟨ip,ij,jh⟩ := h
  have pi := s.bpos ip (ij.trans jh)
  have pj := s.bpos (ip.trans ij) jh
  have a := congrArg (fun x : ℕ => (x:ℝ)) (r.product he n)
  push_cast [Nat.cast_sub (s.pat.descending i j ip ij jh.le).le] at a
  unfold sep
  field_simp
  linarith [congrArg (fun x : ℝ => (K:ℝ)*x) a]

theorem Root.divides (r : s.Root u) {i j : ℕ} (he : (i,j) ∈ s.E) (n : ℕ) :
    s.F i u n ∣ s.Out u (i,j) n ∧ s.F j u n ∣ s.Out u (i,j) n + 1 := by
  refine ⟨dvd_mul_left _ _,?_⟩
  change s.F j u n ∣ s.b j/s.Q^i * (s.I i/s.q (i,j)) * s.F i u n + 1
  rw [← r.edge_eq he n]
  exact dvd_mul_left _ _
end LargeGaps.Frame
