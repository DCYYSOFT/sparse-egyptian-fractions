import Foundation

namespace E287.Extrema

set_option maxHeartbeats 1200000

def OriginalI (q x z r : ℝ) : Prop :=
  0 ≤ q ∧
  q ≤ 2*(1/3200) ∧
  1/2-q-1/20000000000 ≤ x ∧
  x ≤ 27/50 ∧
  2917/10000+(11/50)*(x-(1/2-q-1/20000000000)) ≤ z ∧
  z ≤ q+x ∧
  x-((2917/10000+(11/50)*(x-(1/2-q-1/20000000000)))-3*q-(1/20000000000)) ≤ r ∧
  r ≤ 27/50-((2917/10000+(11/50)*(x-(1/2-q-1/20000000000)))-3*q-(1/20000000000))

def OriginalII (q x z r : ℝ) : Prop :=
  0 ≤ q ∧
  q ≤ 2*(1/3200) ∧
  1/2-q-1/20000000000 ≤ x ∧
  x ≤ 27/50 ∧
  1-3*(2917/10000+(11/50)*(x-(1/2-q-1/20000000000))) ≤ z ∧
  z ≤ 1/4 ∧
  x-(z-(1/20000000000)) ≤ r ∧
  r ≤ 27/50-(z-(1/20000000000))

/-- grouping upper. Continuous upper bound, exact attainment, and sign. -/
theorem A01 :
    (∀ q x z r : ℝ, OriginalI q x z r → (2917/10000+(11/50)*(x-(1/2-q-1/20000000000)))-1/3 ≤ ((-98087499967/3000000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ (2917/10000+(11/50)*(x-(1/2-q-1/20000000000)))-1/3 = ((-98087499967/3000000000000) : ℝ)) ∧
    ((-98087499967/3000000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (27/50), (300637500011/1000000000000), (241237500039/1000000000000), ?_⟩
    norm_num [OriginalI]

/-- grouping smooth. Continuous upper bound, exact attainment, and sign. -/
theorem A02 :
    (∀ q x z r : ℝ, OriginalI q x z r → 1/4-(2917/10000+(11/50)*(x-(1/2-q-1/20000000000))) ≤ ((-417/10000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ 1/4-(2917/10000+(11/50)*(x-(1/2-q-1/20000000000))) = ((-417/10000) : ℝ)) ∧
    ((-417/10000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2917/10000), (2083/10000), ?_⟩
    norm_num [OriginalI]

/-- grouping merge. Continuous upper bound, exact attainment, and sign. -/
theorem A03 :
    (∀ q x z r : ℝ, OriginalI q x z r → 2/7-(2917/10000+(11/50)*(x-(1/2-q-1/20000000000))) ≤ ((-419/70000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ 2/7-(2917/10000+(11/50)*(x-(1/2-q-1/20000000000))) = ((-419/70000) : ℝ)) ∧
    ((-419/70000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2917/10000), (2083/10000), ?_⟩
    norm_num [OriginalI]

/-- total main. Continuous upper bound, exact attainment, and sign. -/
theorem A04 :
    (∀ q x z r : ℝ, OriginalI q x z r → q+x-55/100 ≤ ((-3/320) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ q+x-55/100 = ((-3/320) : ℝ)) ∧
    ((-3/320) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (27/50), (300637500011/1000000000000), (241237500039/1000000000000), ?_⟩
    norm_num [OriginalI]

/-- I diag. Continuous upper bound, exact attainment, and sign. -/
theorem A05 :
    (∀ q x z r : ℝ, OriginalI q x z r → (3*q+(x-r)-(z))/2 ≤ ((-1/40000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ (3*q+(x-r)-(z))/2 = ((-1/40000000000) : ℝ)) ∧
    ((-1/40000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2917/10000), (2083/10000), ?_⟩
    norm_num [OriginalI]

/-- I zero. Continuous upper bound, exact attainment, and sign. -/
theorem A06 :
    (∀ q x z r : ℝ, OriginalI q x z r → (5*q+2*r+(x-r)-3*(z))/4 ≤ ((-58774999997/2000000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ (5*q+2*r+(x-r)-3*(z))/4 = ((-58774999997/2000000000000) : ℝ)) ∧
    ((-58774999997/2000000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (27/50), (300637500011/1000000000000), (241237500039/1000000000000), ?_⟩
    norm_num [OriginalI]

/-- I regular4. Continuous upper bound, exact attainment, and sign. -/
theorem A07 :
    (∀ q x z r : ℝ, OriginalI q x z r → 5*q+4*r+(x-r)-1-(z) ≤ ((-16899999947/500000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ 5*q+4*r+(x-r)-1-(z) = ((-16899999947/500000000000) : ℝ)) ∧
    ((-16899999947/500000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (27/50), (300637500011/1000000000000), (241237500039/1000000000000), ?_⟩
    norm_num [OriginalI]

/-- I exceptional4. Continuous upper bound, exact attainment, and sign. -/
theorem A08 :
    (∀ q x z r : ℝ, OriginalI q x z r → 5*q+4*r+(x-r)-1-(z)+7/32*(2*x-31/16*(q+2*r)) ≤ ((-589149981327/256000000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ 5*q+4*r+(x-r)-1-(z)+7/32*(2*x-31/16*(q+2*r)) = ((-589149981327/256000000000000) : ℝ)) ∧
    ((-589149981327/256000000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (27/50), (300637500011/1000000000000), (241237500039/1000000000000), ?_⟩
    norm_num [OriginalI]

/-- I switched length. Continuous upper bound, exact attainment, and sign. -/
theorem A09 :
    (∀ q x z r : ℝ, OriginalI q x z r → 2*r+(x-r)+(z)-1-375/512*(q+2*r) ≤ ((-8020500004641/256000000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ 2*r+(x-r)+(z)-1-375/512*(q+2*r) = ((-8020500004641/256000000000000) : ℝ)) ∧
    ((-8020500004641/256000000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (27/50), (27/50), (239500000039/1000000000000), ?_⟩
    norm_num [OriginalI]

/-- I Q<R. Continuous upper bound, exact attainment, and sign. -/
theorem A10 :
    (∀ q x z r : ℝ, OriginalI q x z r → q-r ≤ ((-2083/10000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ q-r = ((-2083/10000) : ℝ)) ∧
    ((-2083/10000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2917/10000), (2083/10000), ?_⟩
    norm_num [OriginalI]

/-- I Q2R2S. Continuous upper bound, exact attainment, and sign. -/
theorem A11 :
    (∀ q x z r : ℝ, OriginalI q x z r → 2*q+2*r+(x-r)-1 ≤ ((-217512499961/1000000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ 2*q+2*r+(x-r)-1 = ((-217512499961/1000000000000) : ℝ)) ∧
    ((-217512499961/1000000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (27/50), (300637500011/1000000000000), (241237500039/1000000000000), ?_⟩
    norm_num [OriginalI]

/-- I Q2S. Continuous upper bound, exact attainment, and sign. -/
theorem A12 :
    (∀ q x z r : ℝ, OriginalI q x z r → 2*q+(x-r)-(z) ≤ ((-1/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ 2*q+(x-r)-(z) = ((-1/20000000000) : ℝ)) ∧
    ((-1/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2917/10000), (2083/10000), ?_⟩
    norm_num [OriginalI]

/-- I Qx. Continuous upper bound, exact attainment, and sign. -/
theorem A13 :
    (∀ q x z r : ℝ, OriginalI q x z r → q+1-x-2*(z) ≤ ((-1642999999/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ q+1-x-2*(z) = ((-1642999999/20000000000) : ℝ)) ∧
    ((-1642999999/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (2917/10000), (4191/20000), ?_⟩
    norm_num [OriginalI]

/-- I C. Continuous upper bound, exact attainment, and sign. -/
theorem A14 :
    (∀ q x z r : ℝ, OriginalI q x z r → 24/100-(x-r)+q/2 ≤ ((-88874999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ 24/100-(x-r)+q/2 = ((-88874999/10000000000) : ℝ)) ∧
    ((-88874999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (2917/10000), (5003500001/20000000000), ?_⟩
    norm_num [OriginalI]

/-- I length small. Continuous upper bound, exact attainment, and sign. -/
theorem A15 :
    (∀ q x z r : ℝ, OriginalI q x z r → 29/100-375/512*(q+2*r) ≤ ((-1549/102400) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalI q x z r ∧ 29/100-375/512*(q+2*r) = ((-1549/102400) : ℝ)) ∧
    ((-1549/102400) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2917/10000), (2083/10000), ?_⟩
    norm_num [OriginalI]

/-- II natural diag. Continuous upper bound, exact attainment, and sign. -/
theorem A16 :
    (∀ q x z r : ℝ, OriginalII q x z r → 3*q+r-(x-r)/2+(z)-1/2 ≤ ((-2624999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ 3*q+r-(x-r)/2+(z)-1/2 = ((-2624999/10000000000) : ℝ)) ∧
    ((-2624999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (1249/10000), (8302000001/20000000000), ?_⟩
    norm_num [OriginalII]

/-- II natural spectral. Continuous upper bound, exact attainment, and sign. -/
theorem A17 :
    (∀ q x z r : ℝ, OriginalII q x z r → 5*q/2+r/2+5*(z)/4-1/2+7/64*(r-q/2) ≤ ((-11843749961/1280000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ 5*q/2+r/2+5*(z)/4-1/2+7/64*(r-q/2) = ((-11843749961/1280000000000) : ℝ)) ∧
    ((-11843749961/1280000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (1/4), (5800000001/20000000000), ?_⟩
    norm_num [OriginalII]

/-- II enlarged diag2. Continuous upper bound, exact attainment, and sign. -/
theorem A18 :
    (∀ q x z r : ℝ, OriginalII q x z r → 6*q+2*((z)-(x-r))-(z) ≤ ((-199499999/5000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ 6*q+2*((z)-(x-r))-(z) = ((-199499999/5000000000) : ℝ)) ∧
    ((-199499999/5000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (1249/10000), (8302000001/20000000000), ?_⟩
    norm_num [OriginalII]

/-- II enlarged spectral2. Continuous upper bound, exact attainment, and sign. -/
theorem A19 :
    (∀ q x z r : ℝ, OriginalII q x z r → 5*q+((z)-(x-r))+(z)/2-r+7/32*(r-q/2) ≤ ((-37043749961/640000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ 5*q+((z)-(x-r))+(z)/2-r+7/32*(r-q/2) = ((-37043749961/640000000000) : ℝ)) ∧
    ((-37043749961/640000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (1/4), (5800000001/20000000000), ?_⟩
    norm_num [OriginalII]

/-- II Q4/S. Continuous upper bound, exact attainment, and sign. -/
theorem A20 :
    (∀ q x z r : ℝ, OriginalII q x z r → 4*q-(x-r) ≤ ((-817749999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ 4*q-(x-r) = ((-817749999/10000000000) : ℝ)) ∧
    ((-817749999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (1249/10000), (8302000001/20000000000), ?_⟩
    norm_num [OriginalII]

/-- II Q4R2V. Continuous upper bound, exact attainment, and sign. -/
theorem A21 :
    (∀ q x z r : ℝ, OriginalII q x z r → 4*q+2*r+(z)-1 ≤ ((-15587499867/1000000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ 4*q+2*r+(z)-1 = ((-15587499867/1000000000000) : ℝ)) ∧
    ((-15587499867/1000000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (27/50), (98087499967/1000000000000), (441912500083/1000000000000), ?_⟩
    norm_num [OriginalII]

/-- II C. Continuous upper bound, exact attainment, and sign. -/
theorem A22 :
    (∀ q x z r : ℝ, OriginalII q x z r → 1/5-r+q/2 ≤ ((-157/3200) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ 1/5-r+q/2 = ((-157/3200) : ℝ)) ∧
    ((-157/3200) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (1/4), (399/1600), ?_⟩
    norm_num [OriginalII]

/-- II S. Continuous upper bound, exact attainment, and sign. -/
theorem A23 :
    (∀ q x z r : ℝ, OriginalII q x z r → 1/26-(x-r) ≤ ((-5955749987/130000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ 1/26-(x-r) = ((-5955749987/130000000000) : ℝ)) ∧
    ((-5955749987/130000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (1249/10000), (8302000001/20000000000), ?_⟩
    norm_num [OriginalII]

/-- II V. Continuous upper bound, exact attainment, and sign. -/
theorem A24 :
    (∀ q x z r : ℝ, OriginalII q x z r → 1/15-(z) ≤ ((-94262499901/3000000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ 1/15-(z) = ((-94262499901/3000000000000) : ℝ)) ∧
    ((-94262499901/3000000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (27/50), (98087499967/1000000000000), (441912500083/1000000000000), ?_⟩
    norm_num [OriginalII]

/-- II M. Continuous upper bound, exact attainment, and sign. -/
theorem A25 :
    (∀ q x z r : ℝ, OriginalII q x z r → (z)-26/100 ≤ ((-1/100) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ (z)-26/100 = ((-1/100) : ℝ)) ∧
    ((-1/100) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (1/4), (1/4), ?_⟩
    norm_num [OriginalII]

/-- II R1. Continuous upper bound, exact attainment, and sign. -/
theorem A26 :
    (∀ q x z r : ℝ, OriginalII q x z r → r+3*(q+(z))/2-1+(1/20000000000) ≤ ((-3340624999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ r+3*(q+(z))/2-1+(1/20000000000) = ((-3340624999/10000000000) : ℝ)) ∧
    ((-3340624999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (9987499999/20000000000), (1/4), (5800000001/20000000000), ?_⟩
    norm_num [OriginalII]

/-- II R2. Continuous upper bound, exact attainment, and sign. -/
theorem A27 :
    (∀ q x z r : ℝ, OriginalII q x z r → r+(x-r)-1+(1/20000000000) ≤ ((-9199999999/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ r+(x-r)-1+(1/20000000000) = ((-9199999999/20000000000) : ℝ)) ∧
    ((-9199999999/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (27/50), (98499999967/1000000000000), (441500000083/1000000000000), ?_⟩
    norm_num [OriginalII]

/-- II mixed. Continuous upper bound, exact attainment, and sign. -/
theorem A28 :
    (∀ q x z r : ℝ, OriginalII q x z r → (x-r)+q+r-56/100 ≤ ((-31/1600) : ℝ)) ∧
    (∃ q x z r : ℝ, OriginalII q x z r ∧ (x-r)+q+r-56/100 = ((-31/1600) : ℝ)) ∧
    ((-31/1600) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold OriginalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/1600), (27/50), (98087499967/1000000000000), (441912500083/1000000000000), ?_⟩
    norm_num [OriginalII]

def ModifiedI (q x z r : ℝ) : Prop :=
  0 ≤ q ∧
  q ≤ 2*(131/250000) ∧
  1/2-q-1/20000000000 ≤ x ∧
  x ≤ 5417/10000 ∧
  2891/10000+(1/3)*(x-(1/2-q-1/20000000000)) ≤ z ∧
  z ≤ q+x ∧
  x-((2891/10000+(1/3)*(x-(1/2-q-1/20000000000)))-3*q-(1/20000000000)) ≤ r ∧
  r ≤ 5417/10000-((2891/10000+(1/3)*(x-(1/2-q-1/20000000000)))-3*q-(1/20000000000))

def ModifiedII (q x z r : ℝ) : Prop :=
  0 ≤ q ∧
  q ≤ 2*(131/250000) ∧
  1/2-q-1/20000000000 ≤ x ∧
  x ≤ 5417/10000 ∧
  1-3*(2891/10000+(1/3)*(x-(1/2-q-1/20000000000))) ≤ z ∧
  z ≤ 1/4 ∧
  x-(z-(1/20000000000)) ≤ r ∧
  r ≤ 5417/10000-(z-(1/20000000000))

/-- grouping upper. Continuous upper bound, exact attainment, and sign. -/
theorem B01 :
    (∀ q x z r : ℝ, ModifiedI q x z r → (2891/10000+(1/3)*(x-(1/2-q-1/20000000000)))-1/3 ≤ ((-1799039999/60000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ (2891/10000+(1/3)*(x-(1/2-q-1/20000000000)))-1/3 = ((-1799039999/60000000000) : ℝ)) ∧
    ((-1799039999/60000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (6066986667/20000000000), (2414946667/10000000000), ?_⟩
    norm_num [ModifiedI]

/-- grouping smooth. Continuous upper bound, exact attainment, and sign. -/
theorem B02 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 1/4-(2891/10000+(1/3)*(x-(1/2-q-1/20000000000))) ≤ ((-391/10000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 1/4-(2891/10000+(1/3)*(x-(1/2-q-1/20000000000))) = ((-391/10000) : ℝ)) ∧
    ((-391/10000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2891/10000), (2109/10000), ?_⟩
    norm_num [ModifiedI]

/-- grouping merge. Continuous upper bound, exact attainment, and sign. -/
theorem B03 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 2/7-(2891/10000+(1/3)*(x-(1/2-q-1/20000000000))) ≤ ((-237/70000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 2/7-(2891/10000+(1/3)*(x-(1/2-q-1/20000000000))) = ((-237/70000) : ℝ)) ∧
    ((-237/70000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2891/10000), (2109/10000), ?_⟩
    norm_num [ModifiedI]

/-- total main. Continuous upper bound, exact attainment, and sign. -/
theorem B04 :
    (∀ q x z r : ℝ, ModifiedI q x z r → q+x-55/100 ≤ ((-1813/250000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ q+x-55/100 = ((-1813/250000) : ℝ)) ∧
    ((-1813/250000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (6066986667/20000000000), (2414946667/10000000000), ?_⟩
    norm_num [ModifiedI]

/-- I diag. Continuous upper bound, exact attainment, and sign. -/
theorem B05 :
    (∀ q x z r : ℝ, ModifiedI q x z r → (3*q+(x-r)-(z))/2 ≤ ((-1/40000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ (3*q+(x-r)-(z))/2 = ((-1/40000000000) : ℝ)) ∧
    ((-1/40000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2891/10000), (2109/10000), ?_⟩
    norm_num [ModifiedI]

/-- I zero. Continuous upper bound, exact attainment, and sign. -/
theorem B06 :
    (∀ q x z r : ℝ, ModifiedI q x z r → (5*q+2*r+(x-r)-3*(z))/4 ≤ ((-26841/1000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ (5*q+2*r+(x-r)-3*(z))/4 = ((-26841/1000000) : ℝ)) ∧
    ((-26841/1000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (2891/10000), (5114880001/20000000000), ?_⟩
    norm_num [ModifiedI]

/-- I regular4. Continuous upper bound, exact attainment, and sign. -/
theorem B07 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 5*q+4*r+(x-r)-1-(z) ≤ ((-176759999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 5*q+4*r+(x-r)-1-(z) = ((-176759999/10000000000) : ℝ)) ∧
    ((-176759999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (2891/10000), (5114880001/20000000000), ?_⟩
    norm_num [ModifiedI]

/-- I exceptional4. Continuous upper bound, exact attainment, and sign. -/
theorem B08 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 5*q+4*r+(x-r)-1-(z)+7/32*(2*x-31/16*(q+2*r)) ≤ ((-205359859/2560000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 5*q+4*r+(x-r)-1-(z)+7/32*(2*x-31/16*(q+2*r)) = ((-205359859/2560000000000) : ℝ)) ∧
    ((-205359859/2560000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (6066986667/20000000000), (2414946667/10000000000), ?_⟩
    norm_num [ModifiedI]

/-- I switched length. Continuous upper bound, exact attainment, and sign. -/
theorem B09 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 2*r+(x-r)+(z)-1-375/512*(q+2*r) ≤ ((-211647000119/7680000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 2*r+(x-r)+(z)-1-375/512*(q+2*r) = ((-211647000119/7680000000000) : ℝ)) ∧
    ((-211647000119/7680000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (5417/10000), (5417/10000), (7161000001/30000000000), ?_⟩
    norm_num [ModifiedI]

/-- I Q<R. Continuous upper bound, exact attainment, and sign. -/
theorem B10 :
    (∀ q x z r : ℝ, ModifiedI q x z r → q-r ≤ ((-2109/10000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ q-r = ((-2109/10000) : ℝ)) ∧
    ((-2109/10000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2891/10000), (2109/10000), ?_⟩
    norm_num [ModifiedI]

/-- I Q2R2S. Continuous upper bound, exact attainment, and sign. -/
theorem B11 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 2*q+2*r+(x-r)-1 ≤ ((-2147093333/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 2*q+2*r+(x-r)-1 = ((-2147093333/10000000000) : ℝ)) ∧
    ((-2147093333/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (6066986667/20000000000), (2414946667/10000000000), ?_⟩
    norm_num [ModifiedI]

/-- I Q2S. Continuous upper bound, exact attainment, and sign. -/
theorem B12 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 2*q+(x-r)-(z) ≤ ((-1/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 2*q+(x-r)-(z) = ((-1/20000000000) : ℝ)) ∧
    ((-1/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2891/10000), (2109/10000), ?_⟩
    norm_num [ModifiedI]

/-- I Qx. Continuous upper bound, exact attainment, and sign. -/
theorem B13 :
    (∀ q x z r : ℝ, ModifiedI q x z r → q+1-x-2*(z) ≤ ((-1522079999/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ q+1-x-2*(z) = ((-1522079999/20000000000) : ℝ)) ∧
    ((-1522079999/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (2891/10000), (53249/250000), ?_⟩
    norm_num [ModifiedI]

/-- I C. Continuous upper bound, exact attainment, and sign. -/
theorem B14 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 24/100-(x-r)+q/2 ≤ ((-26839999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 24/100-(x-r)+q/2 = ((-26839999/10000000000) : ℝ)) ∧
    ((-26839999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (2891/10000), (5114880001/20000000000), ?_⟩
    norm_num [ModifiedI]

/-- I length small. Continuous upper bound, exact attainment, and sign. -/
theorem B15 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 29/100-375/512*(q+2*r) ≤ ((-1939/102400) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 29/100-375/512*(q+2*r) = ((-1939/102400) : ℝ)) ∧
    ((-1939/102400) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2891/10000), (2109/10000), ?_⟩
    norm_num [ModifiedI]

/-- II natural diag. Continuous upper bound, exact attainment, and sign. -/
theorem B16 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 3*q+r-(x-r)/2+(z)-1/2 ≤ ((-1319999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 3*q+r-(x-r)/2+(z)-1/2 = ((-1319999/10000000000) : ℝ)) ∧
    ((-1319999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1327/10000), (8180000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- II natural spectral. Continuous upper bound, exact attainment, and sign. -/
theorem B17 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 5*q/2+r/2+5*(z)/4-1/2+7/64*(r-q/2) ≤ ((-9193759961/1280000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 5*q/2+r/2+5*(z)/4-1/2+7/64*(r-q/2) = ((-9193759961/1280000000000) : ℝ)) ∧
    ((-9193759961/1280000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (5834000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- II enlarged diag2. Continuous upper bound, exact attainment, and sign. -/
theorem B18 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 6*q+2*((z)-(x-r))-(z) ≤ ((-204579999/5000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 6*q+2*((z)-(x-r))-(z) = ((-204579999/5000000000) : ℝ)) ∧
    ((-204579999/5000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1327/10000), (8180000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- II enlarged spectral2. Continuous upper bound, exact attainment, and sign. -/
theorem B19 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 5*q+((z)-(x-r))+(z)/2-r+7/32*(r-q/2) ≤ ((-35211039961/640000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 5*q+((z)-(x-r))+(z)/2-r+7/32*(r-q/2) = ((-35211039961/640000000000) : ℝ)) ∧
    ((-35211039961/640000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (5834000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- II Q4/S. Continuous upper bound, exact attainment, and sign. -/
theorem B20 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 4*q-(x-r) ≤ ((-857599999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 4*q-(x-r) = ((-857599999/10000000000) : ℝ)) ∧
    ((-857599999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1327/10000), (8180000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- II Q4R2V. Continuous upper bound, exact attainment, and sign. -/
theorem B21 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 4*q+2*r+(z)-1 ≤ ((-47199997/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 4*q+2*r+(z)-1 = ((-47199997/20000000000) : ℝ)) ∧
    ((-47199997/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (1799039999/20000000000), (4517480001/10000000000), ?_⟩
    norm_num [ModifiedII]

/-- II C. Continuous upper bound, exact attainment, and sign. -/
theorem B22 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 1/5-r+q/2 ≤ ((-12107/250000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 1/5-r+q/2 = ((-12107/250000) : ℝ)) ∧
    ((-12107/250000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (31119/125000), ?_⟩
    norm_num [ModifiedII]

/-- II S. Continuous upper bound, exact attainment, and sign. -/
theorem B23 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 1/26-(x-r) ≤ ((-6693759987/130000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 1/26-(x-r) = ((-6693759987/130000000000) : ℝ)) ∧
    ((-6693759987/130000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1327/10000), (8180000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- II V. Continuous upper bound, exact attainment, and sign. -/
theorem B24 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 1/15-(z) ≤ ((-1397119997/60000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 1/15-(z) = ((-1397119997/60000000000) : ℝ)) ∧
    ((-1397119997/60000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (1799039999/20000000000), (4517480001/10000000000), ?_⟩
    norm_num [ModifiedII]

/-- II M. Continuous upper bound, exact attainment, and sign. -/
theorem B25 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (z)-26/100 ≤ ((-1/100) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (z)-26/100 = ((-1/100) : ℝ)) ∧
    ((-1/100) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (1/4), (1/4), ?_⟩
    norm_num [ModifiedII]

/-- II R1. Continuous upper bound, exact attainment, and sign. -/
theorem B26 :
    (∀ q x z r : ℝ, ModifiedII q x z r → r+3*(q+(z))/2-1+(1/20000000000) ≤ ((-3317279999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ r+3*(q+(z))/2-1+(1/20000000000) = ((-3317279999/10000000000) : ℝ)) ∧
    ((-3317279999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (5834000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- II R2. Continuous upper bound, exact attainment, and sign. -/
theorem B27 :
    (∀ q x z r : ℝ, ModifiedII q x z r → r+(x-r)-1+(1/20000000000) ≤ ((-9165999999/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ r+(x-r)-1+(1/20000000000) = ((-9165999999/20000000000) : ℝ)) ∧
    ((-9165999999/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (5417/10000), (1819999999/20000000000), (4507000001/10000000000), ?_⟩
    norm_num [ModifiedII]

/-- II mixed. Continuous upper bound, exact attainment, and sign. -/
theorem B28 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (x-r)+q+r-56/100 ≤ ((-4313/250000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (x-r)+q+r-56/100 = ((-4313/250000) : ℝ)) ∧
    ((-4313/250000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (1799039999/20000000000), (4517480001/10000000000), ?_⟩
    norm_num [ModifiedII]

def ClassicalI (q x z r : ℝ) : Prop :=
  0 ≤ q ∧
  q ≤ 2*(1/1000000) ∧
  1/2-q-1/10000000 ≤ x ∧
  x ≤ 5384/10000 ∧
  2917/10000+(416/1000)*(x-(1/2-q-1/10000000)) ≤ z ∧
  z ≤ q+x ∧
  x-((2917/10000+(416/1000)*(x-(1/2-q-1/10000000)))-3*q-(1/10000000)) ≤ r ∧
  r ≤ 5384/10000-((2917/10000+(416/1000)*(x-(1/2-q-1/10000000)))-3*q-(1/10000000))

def ClassicalII (q x z r : ℝ) : Prop :=
  0 ≤ q ∧
  q ≤ 2*(1/1000000) ∧
  1/2-q-1/10000000 ≤ x ∧
  x ≤ 5384/10000 ∧
  1-3*(2917/10000+(416/1000)*(x-(1/2-q-1/10000000))) ≤ z ∧
  z ≤ 1/4 ∧
  x-(z-(1/10000000)) ≤ r ∧
  r ≤ 5384/10000-(z-(1/10000000))

/-- I diag. Continuous upper bound, exact attainment, and sign. -/
theorem C01 :
    (∀ q x z r : ℝ, ClassicalI q x z r → (3*q+(x-r)-(z))/2 ≤ ((-1/20000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalI q x z r ∧ (3*q+(x-r)-(z))/2 = ((-1/20000000) : ℝ)) ∧
    ((-1/20000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (4999999/10000000), (2917/10000), (2083/10000), ?_⟩
    norm_num [ClassicalI]

/-- I term1. Continuous upper bound, exact attainment, and sign. -/
theorem C02 :
    (∀ q x z r : ℝ, ClassicalI q x z r → 4*q+4*r+2*(x-r)-2 ≤ ((-288581467/625000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalI q x z r ∧ 4*q+4*r+2*(x-r)-2 = ((-288581467/625000000) : ℝ)) ∧
    ((-288581467/625000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (673/1250), (96148523/312500000), (288413533/1250000000), ?_⟩
    norm_num [ClassicalI]

/-- I term2. Continuous upper bound, exact attainment, and sign. -/
theorem C03 :
    (∀ q x z r : ℝ, ClassicalI q x z r → 5*q+4*r+(x-r)-1-(z) ≤ ((-257869/5000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalI q x z r ∧ 5*q+4*r+(x-r)-1-(z) = ((-257869/5000000) : ℝ)) ∧
    ((-257869/5000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (4999979/10000000), (2917/10000), (2467061/10000000), ?_⟩
    norm_num [ClassicalI]

/-- I term3. Continuous upper bound, exact attainment, and sign. -/
theorem C04 :
    (∀ q x z r : ℝ, ClassicalI q x z r → 4*q+3*r+2*(x-r)-1-(z) ≤ ((-170559/1250000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalI q x z r ∧ 4*q+3*r+2*(x-r)-1-(z) = ((-170559/1250000000) : ℝ)) ∧
    ((-170559/1250000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (673/1250), (96148523/312500000), (288413533/1250000000), ?_⟩
    norm_num [ClassicalI]

/-- I term4. Continuous upper bound, exact attainment, and sign. -/
theorem C05 :
    (∀ q x z r : ℝ, ClassicalI q x z r → 5*q+2*r+(x-r)-3*(z) ≤ ((-64193/500000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalI q x z r ∧ 5*q+2*r+(x-r)-3*(z) = ((-64193/500000) : ℝ)) ∧
    ((-64193/500000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (4999979/10000000), (2917/10000), (2467061/10000000), ?_⟩
    norm_num [ClassicalI]

/-- II natural1. Continuous upper bound, exact attainment, and sign. -/
theorem C06 :
    (∀ q x z r : ℝ, ClassicalII q x z r → 3*q+r-(x-r)/2+(z)-1/2 ≤ ((-202349/2500000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalII q x z r ∧ 3*q+r-(x-r)/2+(z)-1/2 = ((-202349/2500000000) : ℝ)) ∧
    ((-202349/2500000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (673/1250), (24054431/312500000), (576782401/1250000000), ?_⟩
    norm_num [ClassicalII]

/-- II natural2. Continuous upper bound, exact attainment, and sign. -/
theorem C07 :
    (∀ q x z r : ℝ, ClassicalII q x z r → 5*q/2+r/2+5*(z)/4-1/2 ≤ ((-865899/20000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalII q x z r ∧ 5*q/2+r/2+5*(z)/4-1/2 = ((-865899/20000000) : ℝ)) ∧
    ((-865899/20000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (4999979/10000000), (1/4), (2884001/10000000), ?_⟩
    norm_num [ClassicalII]

/-- II natural3. Continuous upper bound, exact attainment, and sign. -/
theorem C08 :
    (∀ q x z r : ℝ, ClassicalII q x z r → 17*q/8+3*r/4+(z)-1/2 ≤ ((-1347827/40000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalII q x z r ∧ 17*q/8+3*r/4+(z)-1/2 = ((-1347827/40000000) : ℝ)) ∧
    ((-1347827/40000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (4999979/10000000), (1/4), (2884001/10000000), ?_⟩
    norm_num [ClassicalII]

/-- II enlarged1. Continuous upper bound, exact attainment, and sign. -/
theorem C09 :
    (∀ q x z r : ℝ, ClassicalII q x z r → 6*q+2*((z)-(x-r))-(z) ≤ ((-120209/2500000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalII q x z r ∧ 6*q+2*((z)-(x-r))-(z) = ((-120209/2500000) : ℝ)) ∧
    ((-120209/2500000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (4999979/10000000), (1249/10000), (4135001/10000000), ?_⟩
    norm_num [ClassicalII]

/-- II enlarged2. Continuous upper bound, exact attainment, and sign. -/
theorem C10 :
    (∀ q x z r : ℝ, ClassicalII q x z r → 5*q+((z)-(x-r))+(z)/2-r ≤ ((-1249879/10000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalII q x z r ∧ 5*q+((z)-(x-r))+(z)/2-r = ((-1249879/10000000) : ℝ)) ∧
    ((-1249879/10000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (4999979/10000000), (1/4), (124999/500000), ?_⟩
    norm_num [ClassicalII]

/-- II enlarged3. Continuous upper bound, exact attainment, and sign. -/
theorem C11 :
    (∀ q x z r : ℝ, ClassicalII q x z r → 17*q/4+((z)-(x-r))-r/2 ≤ ((-2115787/20000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ClassicalII q x z r ∧ 17*q/4+((z)-(x-r))-r/2 = ((-2115787/20000000) : ℝ)) ∧
    ((-2115787/20000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ClassicalII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(1/500000), (4999979/10000000), (1/4), (2884001/10000000), ?_⟩
    norm_num [ClassicalII]

/-- I trace length. Continuous upper bound, exact attainment, and sign. -/
theorem D01 :
    (∀ q x z r : ℝ, ModifiedI q x z r → max (0-((q)+(2*r))) (((2*r)+((x-r))-((1-z)))-((q)+(2*r))) ≤ ((-4659000001/30000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ max (0-((q)+(2*r))) (((2*r)+((x-r))-((1-z)))-((q)+(2*r))) = ((-4659000001/30000000000) : ℝ)) ∧
    ((-4659000001/30000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    apply max_le <;> linarith
  · refine ⟨0, (5417/10000), (5417/10000), (7161000001/30000000000), ?_⟩
    norm_num [ModifiedI, max_def]

/-- I trace small argument. Continuous upper bound, exact attainment, and sign. -/
theorem D02 :
    (∀ q x z r : ℝ, ModifiedI q x z r → 24/100+(q)/2-((x-r)) ≤ ((-26839999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ 24/100+(q)/2-((x-r)) = ((-26839999/10000000000) : ℝ)) ∧
    ((-26839999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (2891/10000), (5114880001/20000000000), ?_⟩
    norm_num [ModifiedI]

/-- I frequency length. Continuous upper bound, exact attainment, and sign. -/
theorem D03 :
    (∀ q x z r : ℝ, ModifiedI q x z r → (r+(q+r+(x-r)-(z)))-((q)+(2*r)) ≤ ((-1/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ (r+(q+r+(x-r)-(z)))-((q)+(2*r)) = ((-1/20000000000) : ℝ)) ∧
    ((-1/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2891/10000), (2109/10000), ?_⟩
    norm_num [ModifiedI]

/-- I switch. Continuous upper bound, exact attainment, and sign. -/
theorem D04 :
    (∀ q x z r : ℝ, ModifiedI q x z r → max (0-375/512*((q)+(2*r))) (((2*r)+((x-r))-((1-z)))-375/512*((q)+(2*r))) ≤ ((-211647000119/7680000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ max (0-375/512*((q)+(2*r))) (((2*r)+((x-r))-((1-z)))-375/512*((q)+(2*r))) = ((-211647000119/7680000000000) : ℝ)) ∧
    ((-211647000119/7680000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    apply max_le <;> linarith
  · refine ⟨0, (5417/10000), (5417/10000), (7161000001/30000000000), ?_⟩
    norm_num [ModifiedI, max_def]

/-- I H*Q/R. Continuous upper bound, exact attainment, and sign. -/
theorem D05 :
    (∀ q x z r : ℝ, ModifiedI q x z r → (q+r+(x-r)-(z))+q-r+5/1000000000000000000 ≤ ((-9999999/200000000000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ (q+r+(x-r)-(z))+q-r+5/1000000000000000000 = ((-9999999/200000000000000000) : ℝ)) ∧
    ((-9999999/200000000000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2891/10000), (2109/10000), ?_⟩
    norm_num [ModifiedI]

/-- I diagonal. Continuous upper bound, exact attainment, and sign. -/
theorem D06 :
    (∀ q x z r : ℝ, ModifiedI q x z r → (((1+q+(z)-2*r-(x-r))+(q+(x-r)+(1-z)+r+(q+r+(x-r)-(z))))/2-(1)) ≤ ((-1/40000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ (((1+q+(z)-2*r-(x-r))+(q+(x-r)+(1-z)+r+(q+r+(x-r)-(z))))/2-(1)) = ((-1/40000000000) : ℝ)) ∧
    ((-1/40000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨0, (9999999999/20000000000), (2891/10000), (2109/10000), ?_⟩
    norm_num [ModifiedI]

/-- I zero. Continuous upper bound, exact attainment, and sign. -/
theorem D07 :
    (∀ q x z r : ℝ, ModifiedI q x z r → (((1+q+(z)-2*r-(x-r))+(r+(q+r+(x-r)-(z))-q/2)+((1-z))+((q)+(r+(q+r+(x-r)-(z))))/2)/2-(1)) ≤ ((-26841/1000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ (((1+q+(z)-2*r-(x-r))+(r+(q+r+(x-r)-(z))-q/2)+((1-z))+((q)+(r+(q+r+(x-r)-(z))))/2)/2-(1)) = ((-26841/1000000) : ℝ)) ∧
    ((-26841/1000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (2891/10000), (5114880001/20000000000), ?_⟩
    norm_num [ModifiedI]

/-- I regular. Continuous upper bound, exact attainment, and sign. -/
theorem D08 :
    (∀ q x z r : ℝ, ModifiedI q x z r → (((1+q+(z)-2*r-(x-r))+(r+(q+r+(x-r)-(z))-q/2)+((1-z))+(q)+((2*r)+((2*r)+((x-r))-((1-z))))/2)/2-(1)) ≤ ((-176759999/40000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ (((1+q+(z)-2*r-(x-r))+(r+(q+r+(x-r)-(z))-q/2)+((1-z))+(q)+((2*r)+((2*r)+((x-r))-((1-z))))/2)/2-(1)) = ((-176759999/40000000000) : ℝ)) ∧
    ((-176759999/40000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (2891/10000), (5114880001/20000000000), ?_⟩
    norm_num [ModifiedI]

/-- I exceptional. Continuous upper bound, exact attainment, and sign. -/
theorem D09 :
    (∀ q x z r : ℝ, ModifiedI q x z r → (((1+q+(z)-2*r-(x-r))+(r+(q+r+(x-r)-(z))-q/2)+((1-z))+(q)+((2*r)+((2*r)+((x-r))-((1-z))))/2)/2-(1))+7/128*(2*((x-r))+(2*r)-31/16*((q)+(2*r))) ≤ ((-205359859/10240000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedI q x z r ∧ (((1+q+(z)-2*r-(x-r))+(r+(q+r+(x-r)-(z))-q/2)+((1-z))+(q)+((2*r)+((2*r)+((x-r))-((1-z))))/2)/2-(1))+7/128*(2*((x-r))+(2*r)-31/16*((q)+(2*r))) = ((-205359859/10240000000000) : ℝ)) ∧
    ((-205359859/10240000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedI at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (6066986667/20000000000), (2414946667/10000000000), ?_⟩
    norm_num [ModifiedI]

/-- II H maximum over S with cutoff. Continuous upper bound, exact attainment, and sign. -/
theorem D10 :
    (∀ q x z r : ℝ, ModifiedII q x z r → max (2*q+(2*q+2*r+(x-r)-(1-z))-(x-r)+4/1000000000000000000) (4*q-(x-r)+4/1000000000000000000) ≤ ((-589999962499999/250000000000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ max (2*q+(2*q+2*r+(x-r)-(1-z))-(x-r)+4/1000000000000000000) (4*q-(x-r)+4/1000000000000000000) = ((-589999962499999/250000000000000000) : ℝ)) ∧
    ((-589999962499999/250000000000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    apply max_le <;> linarith
  · refine ⟨(131/125000), (5417/10000), (1799039999/20000000000), (4517480001/10000000000), ?_⟩
    norm_num [ModifiedII, max_def]

/-- II small phase. Continuous upper bound, exact attainment, and sign. -/
theorem D11 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 2*(q+r+(x-r))-2*(1-z)-(z) ≤ ((-83063/125000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 2*(q+r+(x-r))-2*(1-z)-(z) = ((-83063/125000) : ℝ)) ∧
    ((-83063/125000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (1/4), (5834000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- II Q4/S. Continuous upper bound, exact attainment, and sign. -/
theorem D12 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 4*q-(x-r) ≤ ((-857599999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 4*q-(x-r) = ((-857599999/10000000000) : ℝ)) ∧
    ((-857599999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1327/10000), (8180000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- N trace length. Continuous upper bound, exact attainment, and sign. -/
theorem D13 :
    (∀ q x z r : ℝ, ModifiedII q x z r → max (0-((q+2*(z))+(q))) (((q)+(r+(z))-(r))-((q+2*(z))+(q))) ≤ ((-1819999999/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ max (0-((q+2*(z))+(q))) (((q)+(r+(z))-(r))-((q+2*(z))+(q))) = ((-1819999999/20000000000) : ℝ)) ∧
    ((-1819999999/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    apply max_le <;> linarith
  · refine ⟨0, (5417/10000), (1819999999/20000000000), (4507000001/10000000000), ?_⟩
    norm_num [ModifiedII, max_def]

/-- N trace small argument. Continuous upper bound, exact attainment, and sign. -/
theorem D14 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 24/100+(q+2*(z))/2-(r+(z)) ≤ ((-2107/250000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 24/100+(q+2*(z))/2-(r+(z)) = ((-2107/250000) : ℝ)) ∧
    ((-2107/250000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (31119/125000), ?_⟩
    norm_num [ModifiedII]

/-- N frequency length. Continuous upper bound, exact attainment, and sign. -/
theorem D15 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((z)-(x-r))+(z)+(2*q+2*r+(x-r)-(1-z)))-((q+2*(z))+(q)) ≤ ((-131039997/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((z)-(x-r))+(z)+(2*q+2*r+(x-r)-(1-z)))-((q+2*(z))+(q)) = ((-131039997/20000000000) : ℝ)) ∧
    ((-131039997/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (5417/10000), (1799039999/20000000000), (4517480001/10000000000), ?_⟩
    norm_num [ModifiedII]

/-- N diagonal. Continuous upper bound, exact attainment, and sign. -/
theorem D16 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+(((z)-(x-r))+2*q+2*r+2*(z)+(2*q+2*r+(x-r)-(1-z))))/2-((1-z)+2*(z)-(x-r))) ≤ ((-1319999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+(((z)-(x-r))+2*q+2*r+2*(z)+(2*q+2*r+(x-r)-(1-z))))/2-((1-z)+2*(z)-(x-r))) = ((-1319999/10000000000) : ℝ)) ∧
    ((-1319999/10000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1327/10000), (8180000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- N zero. Continuous upper bound, exact attainment, and sign. -/
theorem D17 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q+2*r+(x-r)-(1-z))-q)+(r)+((q+2*(z))+(((z)-(x-r))+(z)+(2*q+2*r+(x-r)-(1-z))))/2)/2-((1-z)+2*(z)-(x-r))) ≤ ((-2868839999/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q+2*r+(x-r)-(1-z))-q)+(r)+((q+2*(z))+(((z)-(x-r))+(z)+(2*q+2*r+(x-r)-(1-z))))/2)/2-((1-z)+2*(z)-(x-r))) = ((-2868839999/20000000000) : ℝ)) ∧
    ((-2868839999/20000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (5834000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- N regular. Continuous upper bound, exact attainment, and sign. -/
theorem D18 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q+2*r+(x-r)-(1-z))-q)+(r)+(q+2*(z))+((q)+((q)+(r+(z))-(r)))/2)/2-((1-z)+2*(z)-(x-r))) ≤ ((-1561199999/40000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q+2*r+(x-r)-(1-z))-q)+(r)+(q+2*(z))+((q)+((q)+(r+(z))-(r)))/2)/2-((1-z)+2*(z)-(x-r))) = ((-1561199999/40000000000) : ℝ)) ∧
    ((-1561199999/40000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (5834000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- N exceptional. Continuous upper bound, exact attainment, and sign. -/
theorem D19 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q+2*r+(x-r)-(1-z))-q)+(r)+(q+2*(z))+((q)+((q)+(r+(z))-(r)))/2)/2-((1-z)+2*(z)-(x-r)))+7/128*(2*(r+(z))-(q+2*(z))) ≤ ((-9193759961/1280000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q+2*r+(x-r)-(1-z))-q)+(r)+(q+2*(z))+((q)+((q)+(r+(z))-(r)))/2)/2-((1-z)+2*(z)-(x-r)))+7/128*(2*(r+(z))-(q+2*(z))) = ((-9193759961/1280000000000) : ℝ)) ∧
    ((-9193759961/1280000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (5834000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- II extra sqrtQ. Continuous upper bound, exact attainment, and sign. -/
theorem D20 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+(((z)-(x-r))+2*q+2*r+2*(z)+(2*q+2*r+(x-r)-(1-z))))/2-((1-z)+2*(z)-(x-r)))+q/2 ≤ ((3920001/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+(((z)-(x-r))+2*q+2*r+2*(z)+(2*q+2*r+(x-r)-(1-z))))/2-((1-z)+2*(z)-(x-r)))+q/2 = ((3920001/10000000000) : ℝ)) ∧
    0 < ((3920001/10000000000) : ℝ) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1327/10000), (8180000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- E trace length. Continuous upper bound, exact attainment, and sign. -/
theorem D21 :
    (∀ q x z r : ℝ, ModifiedII q x z r → max (0-((q+2*(z))+(q))) (((q)+(r+(z))-(r))-((q+2*(z))+(q))) ≤ ((-1819999999/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ max (0-((q+2*(z))+(q))) (((q)+(r+(z))-(r))-((q+2*(z))+(q))) = ((-1819999999/20000000000) : ℝ)) ∧
    ((-1819999999/20000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    apply max_le <;> linarith
  · refine ⟨0, (5417/10000), (1819999999/20000000000), (4507000001/10000000000), ?_⟩
    norm_num [ModifiedII, max_def]

/-- E trace small argument. Continuous upper bound, exact attainment, and sign. -/
theorem D22 :
    (∀ q x z r : ℝ, ModifiedII q x z r → 24/100+(q+2*(z))/2-(r+(z)) ≤ ((-2107/250000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ 24/100+(q+2*(z))/2-(r+(z)) = ((-2107/250000) : ℝ)) ∧
    ((-2107/250000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (31119/125000), ?_⟩
    norm_num [ModifiedII]

/-- E frequency length. Continuous upper bound, exact attainment, and sign. -/
theorem D23 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((z)-(x-r))+(z)+(2*q))-((q+2*(z))+(q)) ≤ ((-899519999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((z)-(x-r))+(z)+(2*q))-((q+2*(z))+(q)) = ((-899519999/10000000000) : ℝ)) ∧
    ((-899519999/10000000000) : ℝ) < 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1327/10000), (8180000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- E diagonal. Continuous upper bound, exact attainment, and sign. -/
theorem D24 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+(((z)-(x-r))+2*q+2*r+2*(z)+(2*q)))/2-((1-z)+2*(z)-(x-r))) ≤ ((-204579999/10000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+(((z)-(x-r))+2*q+2*r+2*(z)+(2*q)))/2-((1-z)+2*(z)-(x-r))) = ((-204579999/10000000000) : ℝ)) ∧
    ((-204579999/10000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1327/10000), (8180000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- E zero. Continuous upper bound, exact attainment, and sign. -/
theorem D25 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q)-q)+(r)+((q+2*(z))+(((z)-(x-r))+(z)+(2*q)))/2)/2-((1-z)+2*(z)-(x-r))) ≤ ((-3478619999/20000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q)-q)+(r)+((q+2*(z))+(((z)-(x-r))+(z)+(2*q)))/2)/2-((1-z)+2*(z)-(x-r))) = ((-3478619999/20000000000) : ℝ)) ∧
    ((-3478619999/20000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (5834000001/20000000000), ?_⟩
    norm_num [ModifiedII]

/-- E regular. Continuous upper bound, exact attainment, and sign. -/
theorem D26 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q)-q)+(r)+(q+2*(z))+((q)+((q)+(r+(z))-(r)))/2)/2-((1-z)+2*(z)-(x-r))) ≤ ((-2374239999/40000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q)-q)+(r)+(q+2*(z))+((q)+((q)+(r+(z))-(r)))/2)/2-((1-z)+2*(z)-(x-r))) = ((-2374239999/40000000000) : ℝ)) ∧
    ((-2374239999/40000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (31119/125000), ?_⟩
    norm_num [ModifiedII]

/-- E exceptional. Continuous upper bound, exact attainment, and sign. -/
theorem D27 :
    (∀ q x z r : ℝ, ModifiedII q x z r → (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q)-q)+(r)+(q+2*(z))+((q)+((q)+(r+(z))-(r)))/2)/2-((1-z)+2*(z)-(x-r)))+7/128*(2*(r+(z))-(q+2*(z))) ≤ ((-35211039961/1280000000000) : ℝ)) ∧
    (∃ q x z r : ℝ, ModifiedII q x z r ∧ (((2*q+((z)-(x-r))+(1-z)+1-2*r-2*(x-r))+((z)+(2*q)-q)+(r)+(q+2*(z))+((q)+((q)+(r+(z))-(r)))/2)/2-((1-z)+2*(z)-(x-r)))+7/128*(2*(r+(z))-(q+2*(z))) = ((-35211039961/1280000000000) : ℝ)) ∧
    ((-35211039961/1280000000000) : ℝ) + 1/1000000000000000 < -(1/80000000000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro q x z r H
    unfold ModifiedII at H
    rcases H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    linarith
  · refine ⟨(131/125000), (9979039999/20000000000), (1/4), (5834000001/20000000000), ?_⟩
    norm_num [ModifiedII]

end E287.Extrema
