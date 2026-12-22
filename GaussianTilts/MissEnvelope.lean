module

public import GaussianTilts.MissConvolution

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

/-! A uniform bound on the possible decrease contributed by a negative pair. -/

theorem mills_lower : ∀ᶠ u : ℝ in atTop,
    Real.exp (-u^2) / u^2 ≤ 8*π * (tail u)^2 := by
  have hc : 0 < (√(2*π))⁻¹ := by positivity
  filter_upwards [eventually_gt_atTop 0,
    mills_limit.eventually (lt_mem_nhds (half_lt_self hc))] with u hu h
  have ha : 1 ≤ √(2*π) * (u*tail u*Real.exp (u^2/2)) * 2 := by
    have h0 : 0 < √(2*π) := by positivity
    change (√(2*π))⁻¹/2 < u*tail u*Real.exp (u^2/2) at h
    rw [← one_div,div_lt_iff₀ (by norm_num),div_lt_iff₀ h0] at h
    linarith
  have hb := pow_le_pow_left₀ (by norm_num) ha 2
  rw [one_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow,
    ← Real.exp_natCast_mul,show ((2:ℕ):ℝ) * (u^2/2) = u^2 by push_cast; ring] at hb
  rw [Real.exp_neg,← one_div,div_div,div_le_iff₀ (by positivity)]
  linarith

theorem pair_envelope {s u a k q : ℝ} (hs : 0 < s) (hu : 0 < u) (ha : 0 ≤ a)
    (hk : 1 ≤ k) (hq : 0 < q) (h : q = k^2 - a) :
    a / (s*k^2) * (s/√q * Real.exp (-(k*u)^2/q)) ≤ Real.exp (-u^2) / u^2 := by
  let z := a/q
  have hz : 0 ≤ z := by unfold z; positivity
  have hk' := zero_lt_one.trans_le hk
  have hq' : 0 < √q := by positivity
  have hroot : √q ≤ k^2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨sq_nonneg _,by nlinarith [show 1 ≤ k^2 from one_le_pow₀ hk]⟩
  have hcoef : a / (s*k^2) * (s/√q) ≤ z := by
    calc
      _ = z * (√q / k^2) := by
        unfold z
        field_simp
        rw [Real.sq_sqrt hq.le]
      _ ≤ z := mul_le_of_le_one_right hz (div_le_one_of_le₀ hroot (sq_nonneg _))
  have he : -(k*u)^2/q = -u^2 + -(z*u^2) := by
    unfold z
    field_simp
    rw [h]
    ring
  have hz' : z * Real.exp (-(z*u^2)) ≤ 1/u^2 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.add_one_le_exp (z*u^2)]
  rw [← mul_assoc,he,Real.exp_add]
  calc
    _ ≤ z * (Real.exp (-u^2) * Real.exp (-(z*u^2))) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = Real.exp (-u^2) * (z * Real.exp (-(z*u^2))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hz' (Real.exp_pos _).le).trans_eq (by ring)

end GaussianTilts.Miss
