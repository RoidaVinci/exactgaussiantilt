module
public import GaussianTilts.BalancedAngular

@[expose] public section

/-! Rational sector prices for 16 tested anchor slots. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option maxHeartbeats 550000

theorem height16 : 4.25 ≤ height 16 := by
  norm_num [height]

theorem diameter16 : (diameter 16:ℝ) ≤ 1.03078 := by
  apply diameter_cert <;> norm_num

theorem price16_0 : anglePrice false 16 0 ≤ 0.07583 := by
  apply angle_price_le (t := 1.4726) first_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 1.438) (y := 0.9374235) (p := 0.141888200276) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price16_1 : anglePrice false 16 1 ≤ 0.07286 := by
  apply angle_price_le (t := 1.4917) first_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 1.459) (y := 0.9356431) (p := 0.137637381814) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price16_2 : anglePrice false 16 2 ≤ 0.05656 := by
  apply angle_price_le (t := 1.6126) first_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 1.588) (y := 0.9242206) (p := 0.113079324261) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price16_3 : anglePrice false 16 3 ≤ 0.03506 := by
  apply angle_price_le (t := 1.8287) first_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 1.814) (y := 0.9022794) (p := 0.076989157824) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price16_4 : anglePrice false 16 4 ≤ 0.0168 := by
  apply angle_price_le (t := 2.1331) first_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 2.127) (y := 0.8681602) (p := 0.041549982949) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price16_5 : anglePrice false 16 5 ≤ 0.006 := by
  apply angle_price_le (t := 2.516) first_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 2.514) (y := 0.8207752) (p := 0.016926240438) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price16_6 : anglePrice false 16 6 ≤ 0.00155 := by
  apply angle_price_le (t := 2.9597) first_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 2.959) (y := 0.7606249) (p := 0.005008428894) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem price16_7 : anglePrice false 16 7 ≤ 0.00029 := by
  apply angle_price_le (t := 3.4462) first_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 3.446) (y := 0.6899811) (p := 0.001052853670) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem angular16 : angular false 16 ≤ 0.034 := by
  apply angular_bound _ _ ![0.07583,0.07286,0.05656,0.03506,0.0168,0.006,0.00155,0.00029]
  · intro i
    fin_cases i
    · exact price16_0
    · exact price16_1
    · exact price16_2
    · exact price16_3
    · exact price16_4
    · exact price16_5
    · exact price16_6
    · exact price16_7
  · norm_num [Fin.sum_univ_succ]

set_option maxHeartbeats 550000

theorem priceHeavy_0 : anglePrice true 16 0 ≤ 1 := psi_one _

theorem priceHeavy_1 : anglePrice true 16 1 ≤ 1 := psi_one _

theorem priceHeavy_2 : anglePrice true 16 2 ≤ 1 := psi_one _

theorem priceHeavy_3 : anglePrice true 16 3 ≤ 1 := psi_one _

theorem priceHeavy_4 : anglePrice true 16 4 ≤ 1 := psi_one _

theorem priceHeavy_5 : anglePrice true 16 5 ≤ 0.22285 := by
  apply angle_price_le (t := 0.8988) second_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 0.771) (y := 0.9815952) (p := 0.296409222434) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem priceHeavy_6 : anglePrice true 16 6 ≤ 0.03837 := by
  apply angle_price_le (t := 1.7889) second_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 1.773) (y := 0.9064357) (p := 0.082863815379) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem priceHeavy_7 : anglePrice true 16 7 ≤ 0.00287 := by
  apply angle_price_le (t := 2.7651) second_drift height16 diameter16 (by norm_num)
  · norm_num [directionCap,cosCap,Fin.rev]
  · apply psi_cert (z := 2.764) (y := 0.7876193) (p := 0.008750532670) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]

theorem angularHeavy : angular true 16 ≤ 0.659 := by
  apply angular_bound _ _ ![1,1,1,1,1,0.22285,0.03837,0.00287]
  · intro i
    fin_cases i
    · exact priceHeavy_0
    · exact priceHeavy_1
    · exact priceHeavy_2
    · exact priceHeavy_3
    · exact priceHeavy_4
    · exact priceHeavy_5
    · exact priceHeavy_6
    · exact priceHeavy_7
  · norm_num [Fin.sum_univ_succ]

end GaussianTilts.Paper.Balanced.Wrapper
