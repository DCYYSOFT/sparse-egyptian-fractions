import Erdos287.R78Core

namespace Erdos287.R78
set_option maxRecDepth 32000
set_option maxHeartbeats 0
/-- The old bracket cannot decide this floor. This is only a numerical
    precision issue and is independent of whether the row is admissible. -/
theorem fixed_bracket_separates :
    upperFloor (128450869259,127) 600 = lowerFloor (128450869259,127) 600 + 2 := by
  decide +kernel

theorem refined_bracket_agrees :
    exactEnd (128450869259,127) = lowerFloor (128450869259,127) 650 :=
  floor_eq _ 650 (by decide) (by decide +kernel)

#print axioms fixed_bracket_separates
#print axioms refined_bracket_agrees
end Erdos287.R78
