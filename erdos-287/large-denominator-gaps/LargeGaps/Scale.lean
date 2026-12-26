import LargeGaps.Subpower
namespace LargeGaps

theorem box_scale {m x y M X Y A H l : ℝ} (mp : 0 < M) (xp : 0 < X) (yp : 0 < Y)
    (ap : 0 < A) (_hp : 0 < H) (hm : M ≤ m) (hm' : m ≤ 2*M)
    (hx : X ≤ x) (hx' : x ≤ 2*X) (hy : Y ≤ y) (hy' : y ≤ 2*Y)
    (hl : H ≤ |l|) :
    |A/(m*x)/y| ≤ A/(M*X*Y) ∧ H*(A/(M*X*Y))/8 ≤ |l*(A/(m*x))/y| := by
  have a := mp.trans_le hm
  have b := xp.trans_le hx
  have c := yp.trans_le hy
  constructor
  · rw [abs_of_pos (by positivity),div_div]
    gcongr
  · rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < A/(m*x)),abs_of_pos c,
      ← mul_div_assoc,div_div,← mul_div_assoc,div_div]
    have high : m*x*y ≤ M*X*Y*8 := by
      calc
        _ ≤ 2*M*(2*X)*(2*Y) := by gcongr
        _ = _ := by ring
    gcongr
end LargeGaps
