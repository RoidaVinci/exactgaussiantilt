module
public import GaussianTilts.BalancedInteger

@[expose] public section

/-! Certified scalar likelihood lower bounds at the eight interpolation
knots. The integers in each coefficient test specify the shifted mean,
variance and a proposed upper bound for a polynomial average. -/

open Real Finset
noncomputable section
namespace GaussianTilts.Paper.Balanced.Moments

theorem knot0_1 : -3.900912 ≤ sharper 24 2.9 0 := by
  have e : (-3.900912:ℝ) = 2.9*0 - 48*0.081269 - 0 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0) (y := 1)
    (by norm_num) (by norm_num) boundE1 oddO1 boundO1
  · apply predicted_le (m := 0) (v := 403680000) (Y := 81269) coeffsE1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 0) (v := 403680000) (Y := 0) coeffsO1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot0_2 : -17.8644 ≤ sharper 24 6.9 0 := by
  have e : (-17.8644:ℝ) = 6.9*0 - 48*0.372175 - 0 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0) (y := 1)
    (by norm_num) (by norm_num) boundE2 oddO2 boundO2
  · apply predicted_le (m := 0) (v := 2285280000) (Y := 372175) coeffsE2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 0) (v := 2285280000) (Y := 0) coeffsO2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot281_1 : 3.639246 ≤ sharper 24 2.9 2.81 := by
  have e : (3.639246:ℝ) = 2.9*2.81 - 48*0.093723 - 0.01105 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.146239) (y := 0.9993096135)
    (by norm_num) (by norm_num) boundE1 oddO1 boundO1
  · apply predicted_le (m := 8149) (v := 403680000) (Y := 93723) coeffsE1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 8149) (v := 403680000) (Y := 146239) coeffsO1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot281_2 : -0.864966 ≤ sharper 24 6.9 2.81 := by
  have e : (-0.864966:ℝ) = 6.9*2.81 - 48*0.421317 - 0.03075 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.241651) (y := 0.9980799707)
    (by norm_num) (by norm_num) boundE2 oddO2 boundO2
  · apply predicted_le (m := 19389) (v := 2285280000) (Y := 421317) coeffsE2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 19389) (v := 2285280000) (Y := 241651) coeffsO2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot355_1 : 5.424206 ≤ sharper 24 2.9 3.55 := by
  have e : (5.424206:ℝ) = 2.9*3.55 - 48*0.101108 - 0.01761 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.18404) (y := 0.9988999805)
    (by norm_num) (by norm_num) boundE1 oddO1 boundO1
  · apply predicted_le (m := 10295) (v := 403680000) (Y := 101108) coeffsE1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 10295) (v := 403680000) (Y := 184040) coeffsO1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot355_2 : 2.834796 ≤ sharper 24 6.9 3.55 := by
  have e : (2.834796:ℝ) = 6.9*3.55 - 48*0.450233 - 0.04902 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.302375) (y := 0.9969409385)
    (by norm_num) (by norm_num) boundE2 oddO2 boundO2
  · apply predicted_le (m := 24495) (v := 2285280000) (Y := 450233) coeffsE2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 24495) (v := 2285280000) (Y := 302375) coeffsO2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot554_1 : 9.820328 ≤ sharper 24 2.9 5.54 := by
  have e : (9.820328:ℝ) = 2.9*5.54 - 48*0.129229 - 0.04268 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.283025) (y := 0.9973360547)
    (by norm_num) (by norm_num) boundE1 oddO1 boundO1
  · apply predicted_le (m := 16066) (v := 403680000) (Y := 129229) coeffsE1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 16066) (v := 403680000) (Y := 283025) coeffsO1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot554_2 : 11.28182 ≤ sharper 24 6.9 5.54 := by
  have e : (11.28182:ℝ) = 6.9*5.54 - 48*0.55886 - 0.1189 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.455169) (y := 0.9925962935)
    (by norm_num) (by norm_num) boundE2 oddO2 boundO2
  · apply predicted_le (m := 38226) (v := 2285280000) (Y := 558860) coeffsE2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 38226) (v := 2285280000) (Y := 455169) coeffsO2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot638_1 : 11.50377 ≤ sharper 24 2.9 6.38 := by
  have e : (11.50377:ℝ) = 2.9*6.38 - 48*0.14462 - 0.05647 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.323338) (y := 0.996476846)
    (by norm_num) (by norm_num) boundE1 oddO1 boundO1
  · apply predicted_le (m := 18502) (v := 403680000) (Y := 144620) coeffsE1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 18502) (v := 403680000) (Y := 323338) coeffsO1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot638_2 : 14.231926 ≤ sharper 24 6.9 6.38 := by
  have e : (14.231926:ℝ) = 6.9*6.38 - 48*0.617348 - 0.15737 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.514114) (y := 0.9902125866)
    (by norm_num) (by norm_num) boundE2 oddO2 boundO2
  · apply predicted_le (m := 44022) (v := 2285280000) (Y := 617348) coeffsE2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 44022) (v := 2285280000) (Y := 514114) coeffsO2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot717_1 : 12.996798 ≤ sharper 24 2.9 7.17 := by
  have e : (12.996798:ℝ) = 2.9*7.17 - 48*0.160939 - 0.07113 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.360304) (y := 0.9955642422)
    (by norm_num) (by norm_num) boundE1 oddO1 boundO1
  · apply predicted_le (m := 20793) (v := 403680000) (Y := 160939) coeffsE1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 20793) (v := 403680000) (Y := 360304) coeffsO1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot717_2 : 16.699526 ≤ sharper 24 6.9 7.17 := by
  have e : (16.699526:ℝ) = 6.9*7.17 - 48*0.678648 - 0.19837 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.566168) (y := 0.9876784152)
    (by norm_num) (by norm_num) boundE2 oddO2 boundO2
  · apply predicted_le (m := 49473) (v := 2285280000) (Y := 678648) coeffsE2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 49473) (v := 2285280000) (Y := 566168) coeffsO2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot864_1 : 15.550138 ≤ sharper 24 2.9 8.64 := by
  have e : (15.550138:ℝ) = 2.9*8.64 - 48*0.195899 - 0.10271 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.426365) (y := 0.9936011852)
    (by norm_num) (by norm_num) boundE1 oddO1 boundO1
  · apply predicted_le (m := 25056) (v := 403680000) (Y := 195899) coeffsE1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 25056) (v := 403680000) (Y := 426365) coeffsO1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot864_2 : 20.563184 ≤ sharper 24 6.9 8.64 := by
  have e : (20.563184:ℝ) = 6.9*8.64 - 48*0.807617 - 0.2872 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.653913) (y := 0.9822101417)
    (by norm_num) (by norm_num) boundE2 oddO2 boundO2
  · apply predicted_le (m := 59616) (v := 2285280000) (Y := 807617) coeffsE2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 59616) (v := 2285280000) (Y := 653913) coeffsO2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot900_1 : 16.132256 ≤ sharper 24 2.9 9 := by
  have e : (16.132256:ℝ) = 2.9*9 - 48*0.205343 - 0.11128 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.441963) (y := 0.9930691301)
    (by norm_num) (by norm_num) boundE1 oddO1 boundO1
  · apply predicted_le (m := 26100) (v := 403680000) (Y := 205343) coeffsE1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 26100) (v := 403680000) (Y := 441963) coeffsO1
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

theorem knot900_2 : 21.375946 ≤ sharper 24 6.9 9 := by
  have e : (21.375946:ℝ) = 6.9*9 - 48*0.841928 - 0.31151 := by norm_num
  rw [e]
  apply sharper_bound (Q := 0.673589) (y := 0.9807189293)
    (by norm_num) (by norm_num) boundE2 oddO2 boundO2
  · apply predicted_le (m := 62100) (v := 2285280000) (Y := 841928) coeffsE2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · apply predicted_le (m := 62100) (v := 2285280000) (Y := 673589) coeffsO2
    · norm_num
    · norm_num
    · norm_num
    · decide +kernel
  · norm_num
  · norm_num [Arc.polynomial,sum_range_succ,Nat.factorial]
  · norm_num [B]

end GaussianTilts.Paper.Balanced.Moments
