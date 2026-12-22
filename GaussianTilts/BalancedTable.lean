module

public import GaussianTilts.BalancedChords

@[expose] public section

/-! Six rational entropy tangents cover the entire interval [0,9.7].
The checks below use the elementary exponential bounds, rational
arithmetic, and concavity only. -/

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

set_option maxHeartbeats 800000 in
theorem segment_1 : Certified original 0 3 := by
  refine ⟨⟨0.1228,0.8759,0.0013,3.6008,-0.0312,2.2218⟩,?_,?_,?_⟩
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num [original]
    · dsimp only [original]
      apply exp_coefficient (y := 1.2523854) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [original]
      apply exp_coefficient (y := 0.9980520) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [original]
      apply exp_coefficient (y := 1.1489662) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]

set_option maxHeartbeats 800000 in
theorem segment_2 : Certified original 3 4 := by
  refine ⟨⟨0.0482,0.9489,0.0029,4.5358,-0.1112,1.4198⟩,?_,?_,?_⟩
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num [original]
    · dsimp only [original]
      apply exp_coefficient (y := 1.3277523) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [original]
      apply exp_coefficient (y := 0.9930741) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [original]
      apply exp_coefficient (y := 1.0927938) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]

set_option maxHeartbeats 800000 in
theorem segment_3 : Certified original 4 6 := by
  refine ⟨⟨0.0013,0.9661,0.0326,8.1488,-0.1292,-1.0002⟩,?_,?_,?_⟩
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num [original]
    · dsimp only [original]
      apply exp_coefficient (y := 1.6641259) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [original]
      apply exp_coefficient (y := 0.9919576) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [original]
      apply exp_coefficient (y := 0.9394014) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]

set_option maxHeartbeats 800000 in
theorem segment_4 : Certified original 6 7.5 := by
  refine ⟨⟨0,0.7943,0.2057,0.0000,0.0668,-2.8422⟩,?_,?_,?_⟩
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num [original]
    · dsimp only [original]
      apply exp_coefficient (y := 1.0041838) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [original]
      apply exp_coefficient (y := 0.8372459) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]

set_option maxHeartbeats 800000 in
theorem segment_5 : Certified original 7.5 9 := by
  refine ⟨⟨0,0.538,0.462,0.0000,0.4568,-3.6512⟩,?_,?_,?_⟩
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num [original]
    · dsimp only [original]
      apply exp_coefficient (y := 1.0289615) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [original]
      apply exp_coefficient (y := 0.7959651) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]

set_option maxHeartbeats 800000 in
theorem segment_6 : Certified original 9 9.7 := by
  refine ⟨⟨0,0.2982,0.7018,0.0000,1.0468,-4.0692⟩,?_,?_,?_⟩
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num [original]
    · dsimp only [original]
      apply exp_coefficient (y := 1.0676127) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [original]
      apply exp_coefficient (y := 0.7754398) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]
  · norm_num [delta,Tangent.affine,lower,original,halfCount,effectiveSize]

theorem initial_table {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 9.7) :
    ∃ t : Tangent, t.Valid original ∧ 0 ≤ delta original t x := by
  rcases le_total x 3 with h|h
  · exact certify_segment (by norm_num) segment_1 hx h
  rcases le_total x 4 with h'|h'
  · exact certify_segment (by norm_num) segment_2 h h'
  rcases le_total x 6 with h|h
  · exact certify_segment (by norm_num) segment_3 h' h
  rcases le_total x 7.5 with h'|h'
  · exact certify_segment (by norm_num) segment_4 h h'
  rcases le_total x 9 with h|h
  · exact certify_segment (by norm_num) segment_5 h' h
  exact certify_segment (by norm_num) segment_6 h hy

end GaussianTilts.Paper.Balanced.Arc
