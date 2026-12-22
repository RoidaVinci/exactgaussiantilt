module
public import GaussianTilts.BalancedAngular

@[expose] public section

/-! Rational sector prices for 6, 8, 12 tested anchor slots. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option maxHeartbeats 550000

theorem height6 : 3.26917 ≤ height 6 := by
  apply height_cert (by decide)
  apply exp_reduce (y := 0.94053928) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem diameter6 : (diameter 6:ℝ) ≤ 1.08013 := by
  apply diameter_cert <;> norm_num

theorem price6_0 : anglePrice false 6 0 ≤ 0.41216 := by
  apply angle_price_le (t := 0.5278) first_drift height6 diameter6 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.234) (y := 0.9982904) (p := 0.388224743742) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price6_1 : anglePrice false 6 1 ≤ 0.38195 := by
  apply angle_price_le (t := 0.5753) first_drift height6 diameter6 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.312) (y := 0.9969627) (p := 0.380045379608) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price6_2 : anglePrice false 6 2 ≤ 0.30266 := by
  apply angle_price_le (t := 0.7177) first_drift height6 diameter6 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.527) (y := 0.9913586) (p := 0.347268467576) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price6_3 : anglePrice false 6 3 ≤ 0.20467 := by
  apply angle_price_le (t := 0.9476) first_drift height6 diameter6 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.833) (y := 0.9785494) (p := 0.282031083261) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price6_4 : anglePrice false 6 4 ≤ 0.11595 := by
  apply angle_price_le (t := 1.2575) first_drift height6 diameter6 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.201) (y := 0.9559258) (p := 0.193981282579) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price6_5 : anglePrice false 6 5 ≤ 0.05365 := by
  apply angle_price_le (t := 1.6373) first_drift height6 diameter6 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.614) (y := 0.9218193) (p := 0.108469001435) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price6_6 : anglePrice false 6 6 ≤ 0.01971 := by
  apply angle_price_le (t := 2.0696) first_drift height6 diameter6 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 2.062) (y := 0.8755789) (p := 0.047609924384) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price6_7 : anglePrice false 6 7 ≤ 0.00567 := by
  apply angle_price_le (t := 2.5368) first_drift height6 diameter6 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 2.534) (y := 0.8181897) (p := 0.016093000450) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem angular6 : angular false 6 ≤ 0.188 := by
  apply angular_bound _ _ ![0.41216,0.38195,0.30266,0.20467,0.11595,0.05365,0.01971,0.00567]
  · intro i
    fin_cases i
    · exact price6_0
    · exact price6_1
    · exact price6_2
    · exact price6_3
    · exact price6_4
    · exact price6_5
    · exact price6_6
    · exact price6_7
  · norm_num [Fin.sum_univ_succ]

set_option maxHeartbeats 550000

theorem height8 : 3.55685 ≤ height 8 := by
  apply height_cert (by decide)
  apply exp_reduce (y := 0.95760312) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem diameter8 : (diameter 8:ℝ) ≤ 1.06067 := by
  apply diameter_cert <;> norm_num

theorem price8_0 : anglePrice false 8 0 ≤ 0.25989 := by
  apply angle_price_le (t := 0.8087) first_drift height8 diameter8 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.653) (y := 0.9867632) (p := 0.322388848316) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price8_1 : anglePrice false 8 1 ≤ 0.23941 := by
  apply angle_price_le (t := 0.8571) first_drift height8 diameter8 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.717) (y := 0.9840631) (p := 0.308560301005) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price8_2 : anglePrice false 8 2 ≤ 0.18578 := by
  apply angle_price_le (t := 1.0021) first_drift height8 diameter8 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.901) (y := 0.9749504) (p := 0.265884637144) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price8_3 : anglePrice false 8 3 ≤ 0.12093 := by
  apply angle_price_le (t := 1.2362) first_drift height8 diameter8 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.176) (y := 0.9577026) (p := 0.199831320866) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price8_4 : anglePrice false 8 4 ≤ 0.06437 := by
  apply angle_price_le (t := 1.5518) first_drift height8 diameter8 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.523) (y := 0.9300795) (p := 0.125110583611) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price8_5 : anglePrice false 8 5 ≤ 0.02709 := by
  apply angle_price_le (t := 1.9385) first_drift height8 diameter8 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.928) (y := 0.890331) (p := 0.062200921361) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price8_6 : anglePrice false 8 6 ≤ 0.00882 := by
  apply angle_price_le (t := 2.3788) first_drift height8 diameter8 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 2.375) (y := 0.838392) (p := 0.023775349253) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price8_7 : anglePrice false 8 7 ≤ 0.00218 := by
  apply angle_price_le (t := 2.8546) first_drift height8 diameter8 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 2.853) (y := 0.7754105) (p := 0.006815217773) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem angular8 : angular false 8 ≤ 0.114 := by
  apply angular_bound _ _ ![0.25989,0.23941,0.18578,0.12093,0.06437,0.02709,0.00882,0.00218]
  · intro i
    fin_cases i
    · exact price8_0
    · exact price8_1
    · exact price8_2
    · exact price8_3
    · exact price8_4
    · exact price8_5
    · exact price8_6
    · exact price8_7
  · norm_num [Fin.sum_univ_succ]

set_option maxHeartbeats 550000

theorem height12 : 3.96231 ≤ height 12 := by
  apply height_cert (by decide)
  apply exp_reduce (y := 0.98218007) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem diameter12 : (diameter 12:ℝ) ≤ 1.04084 := by
  apply diameter_cert <;> norm_num

theorem price12_0 : anglePrice false 12 0 ≤ 0.12606 := by
  apply angle_price_le (t := 1.2137) first_drift height12 diameter12 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.151) (y := 0.9594453) (p := 0.205729424609) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price12_1 : anglePrice false 12 1 ≤ 0.11477 := by
  apply angle_price_le (t := 1.263) first_drift height12 diameter12 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.207) (y := 0.9554943) (p := 0.192585021129) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price12_2 : anglePrice false 12 2 ≤ 0.08591 := by
  apply angle_price_le (t := 1.4108) first_drift height12 diameter12 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.371) (y := 0.9429531) (p := 0.155888607449) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price12_3 : anglePrice false 12 3 ≤ 0.05225 := by
  apply angle_price_le (t := 1.6493) first_drift height12 diameter12 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.627) (y := 0.9206064) (p := 0.106207877998) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price12_4 : anglePrice false 12 4 ≤ 0.02509 := by
  apply angle_price_le (t := 1.9709) first_drift height12 diameter12 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.961) (y := 0.8867675) (p := 0.058334997214) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price12_5 : anglePrice false 12 5 ≤ 0.00916 := by
  apply angle_price_le (t := 2.365) first_drift height12 diameter12 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 2.361) (y := 0.840131) (p := 0.024576784223) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price12_6 : anglePrice false 12 6 ≤ 0.00247 := by
  apply angle_price_le (t := 2.8136) first_drift height12 diameter12 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 2.812) (y := 0.7810591) (p := 0.007654472073) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price12_7 : anglePrice false 12 7 ≤ 0.00049 := by
  apply angle_price_le (t := 3.2985) first_drift height12 diameter12 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 3.298) (y := 0.7118415) (p := 0.001734226249) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem angular12 : angular false 12 ≤ 0.053 := by
  apply angular_bound _ _ ![0.12606,0.11477,0.08591,0.05225,0.02509,0.00916,0.00247,0.00049]
  · intro i
    fin_cases i
    · exact price12_0
    · exact price12_1
    · exact price12_2
    · exact price12_3
    · exact price12_4
    · exact price12_5
    · exact price12_6
    · exact price12_7
  · norm_num [Fin.sum_univ_succ]

end GaussianTilts.Paper.Balanced.Wrapper
