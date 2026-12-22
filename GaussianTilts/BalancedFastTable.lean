module
public import GaussianTilts.BalancedKnots
public import GaussianTilts.BalancedMixture

@[expose] public section

/-! Seven log-sum-exp tangents and concavity of the ideal likelihood. -/

open Real Finset
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

open Moments

def FastSegment (a b : ℝ) : Prop :=
  ∃ t : Tangent, t.Valid fast ∧
    2.233*a - 2.649 ≤ t.affine (sharper 24 2.9 a) (sharper 24 6.9 a) ∧
    2.233*b - 2.649 ≤ t.affine (sharper 24 2.9 b) (sharper 24 6.9 b)

theorem endpoints {a b x₁ x₂ y₁ y₂ : ℝ} {t : Tangent}
    (ht : t.Valid fast)
    (h₁ : x₁ ≤ sharper 24 2.9 a) (h₂ : x₂ ≤ sharper 24 6.9 a)
    (h₃ : y₁ ≤ sharper 24 2.9 b) (h₄ : y₂ ≤ sharper 24 6.9 b)
    (ha : 2.233*a - 2.649 ≤ t.affine x₁ x₂)
    (hb : 2.233*b - 2.649 ≤ t.affine y₁ y₂) : FastSegment a b :=
  ⟨t, ht, ha.trans (Tangent.affine_mono ht h₁ h₂),
    hb.trans (Tangent.affine_mono ht h₃ h₄)⟩

theorem chord (ε : Word 24) (l : ℝ) {x a b : ℝ} (h : a < b)
    (ha : a ≤ x) (hb : x ≤ b) :
    (b-x) * sharper 24 l a + (x-a) * sharper 24 l b ≤ (b-a) * ideal ε l x := by
  have hd := sub_pos.mpr h
  have hu := sub_nonneg.mpr hb
  have hv := sub_nonneg.mpr ha
  have hm := (ideal_concave (by decide : 0 < 24) ε l).2
    (Set.mem_univ a) (Set.mem_univ b) (div_nonneg hu hd.le) (div_nonneg hv hd.le)
    (by rw [← add_div]; field_simp; ring)
  simp only [smul_eq_mul] at hm
  rw [show (b-x)/(b-a)*a + (x-a)/(b-a)*b = x by field_simp; ring] at hm
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (ideal_lower (by decide : 0 < 24) ε l a) hu)
    (mul_le_mul_of_nonneg_left (ideal_lower (by decide : 0 < 24) ε l b) hv))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hd,mul_comm (ideal ε l x)] at hm
  exact hm

def FastCertificate (ε : Word 24) (x : ℝ) : Prop :=
  ∃ t : Tangent, t.Valid fast ∧
    2.233*x - 2.649 ≤ t.affine (ideal ε 2.9 x) (ideal ε 6.9 x)

theorem transfer_segment (ε : Word 24) {x a b : ℝ} (h : a < b)
    (hc : FastSegment a b) (ha : a ≤ x) (hb : x ≤ b) : FastCertificate ε x := by
  obtain ⟨t,ht,h₁,h₂⟩ := hc
  refine ⟨t,ht,le_of_mul_le_mul_left ?_ (sub_pos.mpr h)⟩
  have hv := mul_le_mul_of_nonneg_left (chord ε 2.9 h ha hb) ht.v
  have hw := mul_le_mul_of_nonneg_left (chord ε 6.9 h ha hb) ht.w
  have he := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb)
  have hj := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ha)
  unfold Tangent.affine at he hj ⊢
  linarith only [he,hj,hv,hw]

set_option maxHeartbeats 850000 in
theorem fast_segment_1 : FastSegment 0 2.81 := by
  refine endpoints (t := ⟨0.174996,0.824904,0.0001,3.27985,0.06237,5.03695⟩) ?_
    knot0_1 knot0_2 knot281_1 knot281_2 ?_ ?_
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · dsimp only [fast]
      apply exp_coefficient (y := 1.227513557) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 1.0039057326) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 1.3699981302) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [Tangent.affine]
  · norm_num [Tangent.affine]

set_option maxHeartbeats 850000 in
theorem fast_segment_2 : FastSegment 2.81 3.55 := by
  refine endpoints (t := ⟨0.075027,0.924648,0.000325,4.12677,-0.05177,3.85829⟩) ?_
    knot281_1 knot281_2 knot355_1 knot355_2 ?_ ?_
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · dsimp only [fast]
      apply exp_coefficient (y := 1.2942393202) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 0.996769604) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 1.272703178) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [Tangent.affine]
  · norm_num [Tangent.affine]

set_option maxHeartbeats 850000 in
theorem fast_segment_3 : FastSegment 3.55 5.54 := by
  refine endpoints (t := ⟨0.002102,0.984578,0.01332,7.70173,-0.11457,0.1451⟩) ?_
    knot355_1 knot355_2 knot554_1 knot554_2 ?_ ?_
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · dsimp only [fast]
      apply exp_coefficient (y := 1.6182707244) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 0.9928649512) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 1.0091099958) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [Tangent.affine]
  · norm_num [Tangent.affine]

set_option maxHeartbeats 850000 in
theorem fast_segment_4 : FastSegment 5.54 6.38 := by
  refine endpoints (t := ⟨0.000082,0.850529,0.149389,10.94565,0.03178,-2.27219⟩) ?_
    knot554_1 knot554_2 knot638_1 knot638_2 ?_ ?_
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · dsimp only [fast]
      apply exp_coefficient (y := 1.9819934381) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 1.001988224) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 0.8676109536) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [Tangent.affine]
  · norm_num [Tangent.affine]

set_option maxHeartbeats 850000 in
theorem fast_segment_5 : FastSegment 6.38 7.17 := by
  refine endpoints (t := ⟨0.000023,0.72295,0.277027,12.21688,0.1943,-2.88975⟩) ?_
    knot638_1 knot638_2 knot717_1 knot717_2 ?_ ?_
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · dsimp only [fast]
      apply exp_coefficient (y := 2.1458913208) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 1.0122177848) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 0.8347613737) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [Tangent.affine]
  · norm_num [Tangent.affine]

set_option maxHeartbeats 850000 in
theorem fast_segment_6 : FastSegment 7.17 8.64 := by
  refine endpoints (t := ⟨0.000002,0.444573,0.555425,14.65923,0.68053,-3.58537⟩) ?_
    knot717_1 knot717_2 knot864_1 knot864_2 ?_ ?_
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · dsimp only [fast]
      apply exp_coefficient (y := 2.4997778689) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 1.0434506202) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 0.799246696) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [Tangent.affine]
  · norm_num [Tangent.affine]

set_option maxHeartbeats 850000 in
theorem fast_segment_7 : FastSegment 8.64 9 := by
  refine endpoints (t := ⟨0,0.231402,0.768598,15.35237,1.33349,-3.91021⟩) ?_
    knot864_1 knot864_2 knot900_1 knot900_2 ?_ ?_
  · constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num [fast]
    · dsimp only [fast]
      apply exp_coefficient (y := 1.0869146922) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
    · dsimp only [fast]
      apply exp_coefficient (y := 0.7831836022) <;>
        norm_num [polynomial,sum_range_succ,Nat.factorial]
  · norm_num [Tangent.affine]
  · norm_num [Tangent.affine]

theorem fast_table (ε : Word 24) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 9) :
    FastCertificate ε x := by
  rcases le_total x 2.81 with h1|h1
  · exact transfer_segment ε (by norm_num) fast_segment_1 hx h1
  rcases le_total x 3.55 with h2|h2
  · exact transfer_segment ε (by norm_num) fast_segment_2 h1 h2
  rcases le_total x 5.54 with h3|h3
  · exact transfer_segment ε (by norm_num) fast_segment_3 h2 h3
  rcases le_total x 6.38 with h4|h4
  · exact transfer_segment ε (by norm_num) fast_segment_4 h3 h4
  rcases le_total x 7.17 with h5|h5
  · exact transfer_segment ε (by norm_num) fast_segment_5 h4 h5
  rcases le_total x 8.64 with h6|h6
  · exact transfer_segment ε (by norm_num) fast_segment_6 h5 h6
  exact transfer_segment ε (by norm_num) fast_segment_7 h6 hy

end GaussianTilts.Paper.Balanced.Arc
