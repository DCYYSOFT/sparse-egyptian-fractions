import Explicit.BranchCert
namespace Explicit.Lattice.Rays.Cert
open Mark
noncomputable section

def unitScale : ℝ := 10^9
def factor (i k : Entry) := unitScale/(den4 i k:ℝ)
def part (A B : ℤ) (i k : Entry) (v w : ℤ) :=
  branch A B ⟨first i,0,true⟩ ⟨second i,0,true⟩ ⟨first k,-v,true⟩ ⟨second k,-w,true⟩
def net (A B : ℤ) (i k : Entry) :=
  ((part A B i k 0 0).sub (part A B i k 1 0)).sub
    ((part A B i k 0 1).sub (part A B i k 1 1))

theorem piece_scale (i k : Entry) (x y : ℝ) :
    piece i k (x/unitScale) (y/unitScale) = factor i k*
      (96*model (first i) (second i) (first k-x) (second k-y)) := by
  unfold piece inverse4 s z factor den4 model unitScale
  push_cast
  rw [← sub_div,← sub_div,density_div _ _ _ _ _ (by norm_num)]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
  ring

variable {A B : ℤ} {x : ℝ}
theorem part_eq (p : (A:ℝ) ≤ x) (q : x ≤ B) (i k : Entry) (v w : ℤ)
    (h : (part A B i k v w).ok = true) :
    piece i k (v*x/unitScale) (w*x/unitScale) = factor i k*(part A B i k v w).val x := by
  rw [piece_scale]
  refine congrArg (factor i k * ·) (Eq.symm ?_)
  exact fits_branch p q (i := ⟨first i,0,true⟩) (j := ⟨second i,0,true⟩)
    (k := ⟨first k,-v,true⟩) (l := ⟨second k,-w,true⟩)
    (by intro; simp [Line.val]) (by intro; simp [Line.val])
    (by intro; simp [Line.val,sub_eq_add_neg]) (by intro; simp [Line.val,sub_eq_add_neg]) h

theorem net_eq (p : (A:ℝ) ≤ x) (q : x ≤ B) (i k : Entry)
    (h : (net A B i k).ok = true) :
    mixed i k (x/unitScale) = factor i k*(net A B i k).val x := by
  have u (v w : ℤ) :
      Poly.fits x (part A B i k v w) ((part A B i k v w).val x) := fun _ => rfl
  have t := (((u 0 0).sub (u 1 0)).sub ((u 0 1).sub (u 1 1))) h
  change (net A B i k).val x = _ at t
  simp only [net,Poly.sub,Poly.add,Poly.times,Bool.and_eq_true] at h
  rw [mixed,t,mul_sub,mul_sub,mul_sub,← part_eq p q i k 0 0 h.1.1,
    ← part_eq p q i k 1 0 h.1.2,← part_eq p q i k 0 1 h.2.1,← part_eq p q i k 1 1 h.2.2]
  simp
end
end Explicit.Lattice.Rays.Cert
