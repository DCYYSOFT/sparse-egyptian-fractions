import Erdos287.R78Interval
import Erdos287.R78Link2209

namespace Erdos287.R78
open Erdos287.R9
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

/- Independently prove the interval above the exact R77 floor.
   Each step uses only its own prime certificates and placements.
   The starting interval is empty. -/

private theorem interval_177 : Beyond (exactEnd B177.finalPair) :=
  extend_interval (prev := B177.prior) B177.pairs empty_interval (by decide +kernel)
    B177.primes B177.placed

private theorem interval_225 : Beyond (exactEnd B225.finalPair) :=
  extend_interval (prev := B225.prior) B225.pairs interval_177 (by decide +kernel)
    B225.primes B225.placed

private theorem interval_305 : Beyond (exactEnd B305.finalPair) :=
  extend_interval (prev := B305.prior) B305.pairs interval_225 (by decide +kernel)
    B305.primes B305.placed

private theorem interval_385 : Beyond (exactEnd B385.finalPair) :=
  extend_interval (prev := B385.prior) B385.pairs interval_305 (by decide +kernel)
    B385.primes B385.placed

private theorem interval_465 : Beyond (exactEnd B465.finalPair) :=
  extend_interval (prev := B465.prior) B465.pairs interval_385 (by decide +kernel)
    B465.primes B465.placed

private theorem interval_545 : Beyond (exactEnd B545.finalPair) :=
  extend_interval (prev := B545.prior) B545.pairs interval_465 (by decide +kernel)
    B545.primes B545.placed

private theorem interval_625 : Beyond (exactEnd B625.finalPair) :=
  extend_interval (prev := B625.prior) B625.pairs interval_545 (by decide +kernel)
    B625.primes B625.placed

private theorem interval_689 : Beyond (exactEnd B689.finalPair) :=
  extend_interval (prev := B689.prior) B689.pairs interval_625 (by decide +kernel)
    B689.primes B689.placed

private theorem interval_753 : Beyond (exactEnd B753.finalPair) :=
  extend_interval (prev := B753.prior) B753.pairs interval_689 (by decide +kernel)
    B753.primes B753.placed

private theorem interval_817 : Beyond (exactEnd B817.finalPair) :=
  extend_interval (prev := B817.prior) B817.pairs interval_753 (by decide +kernel)
    B817.primes B817.placed

private theorem interval_881 : Beyond (exactEnd B881.finalPair) :=
  extend_interval (prev := B881.prior) B881.pairs interval_817 (by decide +kernel)
    B881.primes B881.placed

private theorem interval_945 : Beyond (exactEnd B945.finalPair) :=
  extend_interval (prev := B945.prior) B945.pairs interval_881 (by decide +kernel)
    B945.primes B945.placed

private theorem interval_1009 : Beyond (exactEnd B1009.finalPair) :=
  extend_interval (prev := B1009.prior) B1009.pairs interval_945 (by decide +kernel)
    B1009.primes B1009.placed

private theorem interval_1073 : Beyond (exactEnd B1073.finalPair) :=
  extend_interval (prev := B1073.prior) B1073.pairs interval_1009 (by decide +kernel)
    B1073.primes B1073.placed

private theorem interval_1137 : Beyond (exactEnd B1137.finalPair) :=
  extend_interval (prev := B1137.prior) B1137.pairs interval_1073 (by decide +kernel)
    B1137.primes B1137.placed

private theorem interval_1201 : Beyond (exactEnd B1201.finalPair) :=
  extend_interval (prev := B1201.prior) B1201.pairs interval_1137 (by decide +kernel)
    B1201.primes B1201.placed

private theorem interval_1265 : Beyond (exactEnd B1265.finalPair) :=
  extend_interval (prev := B1265.prior) B1265.pairs interval_1201 (by decide +kernel)
    B1265.primes B1265.placed

private theorem interval_1329 : Beyond (exactEnd B1329.finalPair) :=
  extend_interval (prev := B1329.prior) B1329.pairs interval_1265 (by decide +kernel)
    B1329.primes B1329.placed

private theorem interval_1393 : Beyond (exactEnd B1393.finalPair) :=
  extend_interval (prev := B1393.prior) B1393.pairs interval_1329 (by decide +kernel)
    B1393.primes B1393.placed

private theorem interval_1457 : Beyond (exactEnd B1457.finalPair) :=
  extend_interval (prev := B1457.prior) B1457.pairs interval_1393 (by decide +kernel)
    B1457.primes B1457.placed

private theorem interval_1521 : Beyond (exactEnd B1521.finalPair) :=
  extend_interval (prev := B1521.prior) B1521.pairs interval_1457 (by decide +kernel)
    B1521.primes B1521.placed

private theorem interval_1585 : Beyond (exactEnd B1585.finalPair) :=
  extend_interval (prev := B1585.prior) B1585.pairs interval_1521 (by decide +kernel)
    B1585.primes B1585.placed

private theorem interval_1649 : Beyond (exactEnd B1649.finalPair) :=
  extend_interval (prev := B1649.prior) B1649.pairs interval_1585 (by decide +kernel)
    B1649.primes B1649.placed

private theorem interval_1713 : Beyond (exactEnd B1713.finalPair) :=
  extend_interval (prev := B1713.prior) B1713.pairs interval_1649 (by decide +kernel)
    B1713.primes B1713.placed

private theorem interval_1777 : Beyond (exactEnd B1777.finalPair) :=
  extend_interval (prev := B1777.prior) B1777.pairs interval_1713 (by decide +kernel)
    B1777.primes B1777.placed

private theorem interval_1841 : Beyond (exactEnd B1841.finalPair) :=
  extend_interval (prev := B1841.prior) B1841.pairs interval_1777 (by decide +kernel)
    B1841.primes B1841.placed

private theorem interval_1905 : Beyond (exactEnd B1905.finalPair) :=
  extend_interval (prev := B1905.prior) B1905.pairs interval_1841 (by decide +kernel)
    B1905.primes B1905.placed

private theorem interval_1961 : Beyond (exactEnd B1961.finalPair) :=
  extend_interval (prev := B1961.prior) B1961.pairs interval_1905 (by decide +kernel)
    B1961.primes B1961.placed

private theorem interval_2017 : Beyond (exactEnd B2017.finalPair) :=
  extend_interval (prev := B2017.prior) B2017.pairs interval_1961 (by decide +kernel)
    B2017.primes B2017.placed

private theorem interval_2065 : Beyond (exactEnd B2065.finalPair) :=
  extend_interval (prev := B2065.prior) B2065.pairs interval_2017 (by decide +kernel)
    B2065.primes B2065.placed

private theorem interval_2113 : Beyond (exactEnd B2113.finalPair) :=
  extend_interval (prev := B2113.prior) B2113.pairs interval_2065 (by decide +kernel)
    B2113.primes B2113.placed

private theorem interval_2161 : Beyond (exactEnd B2161.finalPair) :=
  extend_interval (prev := B2161.prior) B2161.pairs interval_2113 (by decide +kernel)
    B2161.primes B2161.placed

private theorem interval_2209 : Beyond (exactEnd B2209.finalPair) :=
  extend_interval (prev := B2209.prior) B2209.pairs interval_2161 (by decide +kernel)
    B2209.primes B2209.placed

theorem endpoint_eq : exactEnd B2209.finalPair = ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊ := by
  have h := convert_end 5481495030379787 127
  simp only [Nat.cast_ofNat] at h
  exact h

theorem endpoint_decimal : ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊ =
    37627088526740878099843654758653090722995766644605054528972269482537061305145246891404081168000975100150241243878001486562785352173476729176248214337916257300691712945215928854231139479658291502056170994241932290907939580741139239324013027664457476464475933196147000289783371301115068314991810750487519276149417389198016340469208886058462199696088858818326130059021894095836817808233133635840116057344817958665763822651923924157779883804036325940157018013114662037200831206662154250393902013906467258749565024754616526613537031170952578472619058953250816774309519091151834906187023625948066610888416645284981464071564474988001572515774638054201939233337528628902382996913499442779044477077222465983488373368117439479077468460752739104246905622564058114304941163206365158197772146273102909991850698133027429369012194847907309281043100073701912149275311145980458536293650753517505674610993359359469563954993529334711970598561529627671572556305672326353054153768916130415137993322818535468767608278531455673922811037025244888648041947377567650451705231122579635993839613460409724251453209320366336147573623814409346393642238289577170951937239288012557411653702219093547998794002188648929455186971698532272261529384759220876270154128257131540998126306069804048750150388963761675837450587033017349884529481716458474230879438101721857331488664530896034930587626931020318991325453020929652497058630978834426290770197585467722683104499511435452078129620007969033983599888014785691718104844351453976966845947441512592022934608761907778242300636212796424893381412972833624792617751458253502255117669188820437966363224939486732534067231244232703447338096982630018449272079756201226645504907852788204274988493439657719701981629374900415104229121386632132802288206490031561447550593907788442922019839854865743465365165143331598669240814323161950561282571092796830228857355526206987354138359009069223632232006004585654757866934378386712202286094112763123301982170117854518086835224068364755767421866644279422778326 := by
  rw [← endpoint_eq]
  exact B2209.decimal

theorem digits : 10^1999 ≤ ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊ ∧
    ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊ < 10^2000 := by
  rw [endpoint_decimal]
  decide +kernel

theorem strict_extension : ⌊2 * (455308901 : ℝ)^127 * Real.exp 1⌋₊ < ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊ := by
  rw [← Erdos287.R77.endValue_eq, endpoint_decimal]
  decide +kernel

theorem increment (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (lo : ⌊2 * (455308901 : ℝ)^127 * Real.exp 1⌋₊ < s ⟨k-1, by omega⟩)
    (hi : s ⟨k-1, by omega⟩ ≤ ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊) :
    3 ≤ max_gap k s := by
  rw [← start_eq] at lo
  rw [← endpoint_eq] at hi
  exact interval_2209 k hk s hs h0 hu lo hi

theorem finite_R78 (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hu : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hi : s ⟨k-1, by omega⟩ ≤ ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊) :
    3 ≤ max_gap k s := by
  rcases le_or_gt (s ⟨k-1, by omega⟩) ⌊2 * (455308901 : ℝ)^127 * Real.exp 1⌋₊ with h | h
  · exact Erdos287.R77.finite_R77 k hk s hs h0 hu h
  · exact increment k hk s hs h0 hu h hi

/- The original proposition with one bound inserted before its conclusion. -/
theorem frozen_statement :
  let max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  := Finset.sup Finset.univ (fun i : Fin (k - 1) =>
        s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩);
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊ →
      3 ≤ max_gap k s := finite_R78

/- The pre-existing linked proof has exactly the same type. -/
theorem linked_statement :
  let max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  := Finset.sup Finset.univ (fun i : Fin (k - 1) =>
        s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩);
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ ⌊2 * (5481495030379787 : ℝ)^127 * Real.exp 1⌋₊ →
      3 ≤ max_gap k s := B2209.finite

end Erdos287.R78
