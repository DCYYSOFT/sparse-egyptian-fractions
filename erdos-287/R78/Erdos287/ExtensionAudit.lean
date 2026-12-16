import Erdos287.Extension

namespace Erdos287.R72
open Erdos287.R9
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

/-- Check the literal Fin-indexed formula, with only the stated endpoint
    condition inserted. The gap function is defined locally again. -/
theorem frozen_statement :
    let max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ := Finset.sup Finset.univ (fun i : Fin (k - 1) =>
      s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ ≤ ⌊2 * (116946569 : ℝ)^127 * Real.exp (40157/40000)⌋₊ →
      3 ≤ max_gap k s := finite_R72

/-- Match the first uncovered natural number and the last two closed floors. -/
theorem boundary :
    W < endpoint+1 ∧ endpoint+1 ≤ value ∧ value+1 ≤ rowLimit := by
  decide +kernel

/-- The extension gains between 0.3932712900% and 0.3932712901%,
    and the full row gains between 54.66% and 54.67% over R9. -/
theorem gain :
    3932712900 * endpoint < 10^12 * (value - endpoint) ∧
    10^12 * (value - endpoint) < 3932712901 * endpoint ∧
    5466 * endpoint < 10000 * (rowLimit - endpoint) ∧
    10000 * (rowLimit - endpoint) < 5467 * endpoint := by
  decide +kernel

theorem row_decimal : rowLimit =
    362345828140863095516154804267325348290443878152793717071443918223506653385465667907616884584431252464186083553476593402873609021980937868263776945791007877700305490144919051009745642509310965945209917266317164395471826908166704544359309464987763501508391581167059371115742407738752791573415996276088675463522380176897785985899050896275068480725451149056200057572648164020762670437905670551147670970256907076095089883806614136135973135009403249901638654893543527588993044503427629477786661013344546156649706051589048460116745097787757578402583809518625950440048284929718252583474270450739088873222230799386880904002438521728050193971541459501122200053678679337061831772445687721829114567434368490417558491182306236442279129337041888213730646085881950377694410211054949077694231339244781127868408943012882535750869381027686766474399163304110513981179379872517625720044892347315337860646865441060559758176297073196617042158169537929778822778734939767972504226306641147035483469972302004503112247599382300120755635782456495804632 := by decide +kernel

/-- info: 'Erdos287.R9.finite_R9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_R9

/-- info: 'Erdos287.R72.increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms increment

/-- info: 'Erdos287.R72.finite_R72' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_R72

/-- info: 'Erdos287.R72.finite_extra_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_extra_row

/-- info: 'Erdos287.R72.frozen_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frozen_statement

#print axioms frozen_statement
#print axioms gain
#print axioms row_decimal
#print axioms boundary
#print finite_R72
#print finite_extra_row
end Erdos287.R72
