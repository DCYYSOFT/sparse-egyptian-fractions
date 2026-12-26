import LargeGaps.Diagonal
import LargeGaps.Rescale
namespace LargeGaps.Design
open Filter Finset Lines
noncomputable section
variable {g k m : ℕ} {s : Family (g*k)} {a b δ r u C : ℝ}
  (D : Design s.lines a b δ)

def idx {j : ℕ} (hj : j ∈ range g) (l : Fin k) : Fin (g*k) :=
  ⟨j*k+l.val,by have := (label_bounds (mem_range.mp hj) l).2; unfold label at this; omega⟩

def mark (v : SmoothLine) (u : ℝ) (i : Fin (g*k)) (N n : ℕ) :=
  score N u v (s.lines.eval n i) / weightScale g δ k

def markedPrime (i : Fin (g*k)) (n : ℕ) :=
  (if (s.lines.eval n i).Prime then (1:ℝ) else 0) / weightScale g δ k

theorem marked_eq {j : ℕ} (hj : j ∈ range g) (l : Fin k) :
    primeScore s (weightScale g δ k) j l = markedPrime (s := s) (δ := δ) (idx hj l) := by
  funext n
  unfold primeScore markedPrime
  rw [show s.lines.eval n (idx hj l) = s.val (label j l) n from rfl]
  split <;> simp

abbrev Distinct (h : ℕ) := {p : Fin h × Fin h // p.1 ≠ p.2}

theorem distinct_exists {h : ℕ} (hh : 2 ≤ h) : Nonempty (Distinct h) :=
  ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩⟩

theorem establish (v : ShortWeight m g r) (H : D.LocalMeans v.v u C)
    (hr : 0 < r) (hr' : r < 1) (hu : 0 < u) (hu' : u < 1)
    (room : 2*(δ+r)<1) (cut : spacing δ (g*k)*2^scaleCount (g*k) ≤ u) (hk : 0 < k) :
    Nonempty (Estimates s a b (weightScale g δ k) (correlation δ (g*k)) (lineEnergy v.v) C u) := by
  have sz := D.size
  let : Nonempty (Fin (g*k)) := ⟨⟨0,by omega⟩⟩
  let : Nonempty (Distinct (g*k)) := distinct_exists sz
  let X := markedPrime (s := s) (δ := δ)
  let Y := mark (s := s) (δ := δ) v.v u
  obtain ⟨P,p,pl⟩ := lower_envelope (fun i N => mean (D.points N) (D.prob N) (X i)) k 1
    (by
      intro i η he
      unfold X markedPrime weightScale
      simp only [scaled_first _ _ _ hk]
      exact D.prime_low H i η he)
  obtain ⟨Z,z,zl⟩ := lower_envelope (fun i N => mean (D.points N) (D.prob N) (Y i N)) k
    (lineEnergy v.v-C*u^2) (by
      intro i η he
      unfold Y mark weightScale
      simp only [scaled_first _ _ _ hk]
      exact D.raw_low H hr room i η he)
  obtain ⟨A,d,dl⟩ := upper_envelope
    (fun i N => mean (D.points N) (D.prob N) (fun n => Y i N n ^ 2)) k
    (4^((2:ℝ)/u)*lineEnergy v.v/weightScale g δ k) (by
      intro i η he
      simp only [Y,mark,scaled_square]
      exact D.diag_high v hr room hu cut hk i η he)
  obtain ⟨B,o,ol⟩ := upper_envelope (fun i : Distinct (g*k) => fun N =>
    mean (D.points N) (D.prob N) (fun n => Y i.val.1 N n * Y i.val.2 N n)) ((k:ℝ)^2)
    (lineEnergy v.v^2 * correlation δ (g*k)) (by
      intro i η he
      simp only [Y,mark,weightScale,scaled_pair _ _ _ _ hk]
      exact D.pair_high H hu cut _ _ i.property η he)
  refine ⟨⟨D.points,D.prob,(fun N j l => if hj : j ∈ range g then Y (idx hj l) N else 0),
    P,Z,A,B,pl,zl,dl,ol,fun _ he => D.small_atoms he,?_⟩⟩
  have sp : 0 < weightScale g δ k := mul_pos (by positivity) D.beta_pos
  filter_upwards [D.probability,D.majorize v hu' hr'] with N hp hm
  refine ⟨fun n hn => (mem_window D.left.le (D.left.trans D.room).le).mp (mem_filter.mp hn).1,
    hp.2.1,hp.2.2,?_,?_⟩
  · apply le_trans _ (o N (Classical.arbitrary _))
    exact sum_nonneg (fun n hn => mul_nonneg (hp.2.1 n hn) (mul_nonneg
      (div_nonneg (score_nonneg ..) sp.le) (div_nonneg (score_nonneg ..) sp.le)))
  intro j hj l
  simp only [dite_eq_left hj,marked_eq hj l]
  refine ⟨fun n hn => div_le_div_of_nonneg_right (hm n hn _) sp.le,p N _,z N _,d N _,?_⟩
  intro t ne
  apply o N ⟨(idx hj l,idx hj t),?_⟩
  intro e
  apply ne
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
end
end LargeGaps.Design
