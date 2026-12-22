module
public import GaussianTilts.BalancedAngular

@[expose] public section

/-! Rational sector prices for 2, 4 tested anchor slots. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option maxHeartbeats 550000

theorem height2 : 2.17055 ≤ height 2 := by
  apply height_cert (by decide)
  apply exp_reduce (y := 0.87812562) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem diameter2 : (diameter 2:ℝ) ≤ 1.22475 := by
  apply diameter_cert <;> norm_num

theorem price2_0 : anglePrice false 2 0 ≤ 1 := psi_one _

theorem price2_1 : anglePrice false 2 1 ≤ 1 := psi_one _

theorem price2_2 : anglePrice false 2 2 ≤ 1 := psi_one _

theorem price2_3 : anglePrice false 2 3 ≤ 1 := psi_one _

theorem price2_4 : anglePrice false 2 4 ≤ 1 := psi_one _

theorem price2_5 : anglePrice false 2 5 ≤ 0.3997 := by
  apply angle_price_le (t := 0.5469) first_drift height2 diameter2 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.266) (y := 0.9977914) (p := 0.385131462120) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price2_6 : anglePrice false 2 6 ≤ 0.2116 := by
  apply angle_price_le (t := 0.9282) first_drift height2 diameter2 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.809) (y := 0.9797553) (p := 0.287643682021) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price2_7 : anglePrice false 2 7 ≤ 0.09887 := by
  apply angle_price_le (t := 1.3403) first_drift height2 diameter2 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.293) (y := 0.9490961) (p := 0.172956113097) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem angular2 : angular false 2 ≤ 0.714 := by
  apply angular_bound _ _ ![1,1,1,1,1,0.3997,0.2116,0.09887]
  · intro i
    fin_cases i
    · exact price2_0
    · exact price2_1
    · exact price2_2
    · exact price2_3
    · exact price2_4
    · exact price2_5
    · exact price2_6
    · exact price2_7
  · norm_num [Fin.sum_univ_succ]

set_option maxHeartbeats 550000

theorem height4 : 2.8637 ≤ height 4 := by
  apply height_cert (by decide)
  apply exp_reduce (y := 0.91700373) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem diameter4 : (diameter 4:ℝ) ≤ 1.11804 := by
  apply diameter_cert <;> norm_num

theorem price4_0 : anglePrice false 4 0 ≤ 1 := psi_one _

theorem price4_1 : anglePrice false 4 1 ≤ 1 := psi_one _

theorem price4_2 : anglePrice false 4 2 ≤ 1 := psi_one _

theorem price4_3 : anglePrice false 4 3 ≤ 0.39582 := by
  apply angle_price_le (t := 0.5528) first_drift height4 diameter4 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.276) (y := 0.9976224) (p := 0.384089086300) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price4_4 : anglePrice false 4 4 ≤ 0.24129 := by
  apply angle_price_le (t := 0.8522) first_drift height4 diameter4 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 0.711) (y := 0.9843266) (p := 0.309884917298) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price4_5 : anglePrice false 4 5 ≤ 0.12482 := by
  apply angle_price_le (t := 1.2191) first_drift height4 diameter4 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.157) (y := 0.9590302) (p := 0.204309908749) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price4_6 : anglePrice false 4 6 ≤ 0.05365 := by
  apply angle_price_le (t := 1.6367) first_drift height4 diameter4 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 1.614) (y := 0.9218193) (p := 0.108469001435) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price4_7 : anglePrice false 4 7 ≤ 0.01882 := by
  apply angle_price_le (t := 2.0882) first_drift height4 diameter4 (by norm_num)
  · norm_num [directionCap,cosCap]
  · apply psi_cert (z := 2.081) (y := 0.8734277) (p := 0.045772462022) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem angular4 : angular false 4 ≤ 0.48 := by
  apply angular_bound _ _ ![1,1,1,0.39582,0.24129,0.12482,0.05365,0.01882]
  · intro i
    fin_cases i
    · exact price4_0
    · exact price4_1
    · exact price4_2
    · exact price4_3
    · exact price4_4
    · exact price4_5
    · exact price4_6
    · exact price4_7
  · norm_num [Fin.sum_univ_succ]

end GaussianTilts.Paper.Balanced.Wrapper
