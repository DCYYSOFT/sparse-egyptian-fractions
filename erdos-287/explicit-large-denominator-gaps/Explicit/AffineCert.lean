import Explicit.MatrixReduce
namespace Explicit.Lattice.Rays.Cert
noncomputable section
structure Line where
  a : ℤ
  b : ℤ
  ok : Bool := true

namespace Line
def atInt (f : Line) (x : ℤ) := f.a+f.b*x
def val (f : Line) (x : ℝ) := f.a+f.b*x
def add (f g : Line) : Line := ⟨f.a+g.a,f.b+g.b,f.ok && g.ok⟩
def sub (f g : Line) : Line := ⟨f.a-g.a,f.b-g.b,f.ok && g.ok⟩
def choose (A B : ℤ) (f g : Line) (flag : Bool) : Line :=
  if f.atInt A ≤ g.atInt A ∧ f.atInt B ≤ g.atInt B then
    { (if flag then f else g) with ok := f.ok && g.ok }
  else { (if flag then g else f) with ok := f.ok && g.ok && decide (g.atInt A ≤ f.atInt A ∧ g.atInt B ≤ f.atInt B) }
def low (A B : ℤ) (f g : Line) := choose A B f g true
def high (A B : ℤ) (f g : Line) := choose A B f g false
def zero : Line := ⟨0,0,true⟩
variable {A B : ℤ} {f g : Line} {x : ℝ}

theorem ordered (p : (A:ℝ) ≤ x) (q : x ≤ B)
    (h : f.atInt A ≤ g.atInt A ∧ f.atInt B ≤ g.atInt B) : f.val x ≤ g.val x := by
  have t : f.val A ≤ g.val A ∧ f.val B ≤ g.val B := by
    unfold val
    unfold atInt at h
    exact_mod_cast h
  unfold val at *
  rcases le_total (f.b:ℝ) g.b with h|h
  · nlinarith [t.1]
  · nlinarith [t.2]

def fits (x : ℝ) (f : Line) (u : ℝ) := f.ok = true → f.val x = u
variable {u v : ℝ}
theorem fits.add (h : fits x f u) (k : fits x g v) : fits x (f.add g) (u+v) := by
  intro t
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp t
  rw [← h a,← k b]
  simp only [Line.add,val,Int.cast_add]
  ring

theorem fits.sub (h : fits x f u) (k : fits x g v) : fits x (f.sub g) (u-v) := by
  intro t
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp t
  rw [← h a,← k b]
  simp only [Line.sub,val,Int.cast_sub]
  ring

theorem fits.low (h : fits x f u) (k : fits x g v) (p : (A:ℝ) ≤ x) (q : x ≤ B) :
    fits x (Line.low A B f g) (min u v) := by
  unfold Line.low choose
  split
  next t =>
    intro y
    have e : (f.ok && g.ok) = true := y
    simp only [Bool.and_eq_true] at e
    rw [← h e.1,← k e.2,min_eq_left (ordered p q t)]
    rfl
  next =>
    intro y
    simp only [Bool.and_eq_true,decide_eq_true_eq] at y
    rw [← h y.1.1,← k y.1.2,min_eq_right (ordered p q y.2)]
    rfl

theorem fits.high (h : fits x f u) (k : fits x g v) (p : (A:ℝ) ≤ x) (q : x ≤ B) :
    fits x (Line.high A B f g) (max u v) := by
  unfold Line.high choose
  split
  next t =>
    intro y
    have e : (f.ok && g.ok) = true := y
    simp only [Bool.and_eq_true] at e
    rw [← h e.1,← k e.2,max_eq_right (ordered p q t)]
    rfl
  next =>
    intro y
    simp only [Bool.and_eq_true,decide_eq_true_eq] at y
    rw [← h y.1.1,← k y.1.2,max_eq_left (ordered p q y.2)]
    rfl
end Line
end
end Explicit.Lattice.Rays.Cert
