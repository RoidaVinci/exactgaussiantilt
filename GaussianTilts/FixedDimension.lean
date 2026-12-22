module

public import GaussianTilts.FixedLimit
public import GaussianTilts.FixedPowers
public import GaussianTilts.PaperResultsProof

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

open GaussianTilts.Fixed

private theorem space_for_cap {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, 27 * (√(c * Real.log d))^3 ≤ √d := by
  have ht := Real.tendsto_sqrt_atTop.comp (log_nat_top.const_mul_atTop hc)
  filter_upwards [log_small (show (0:ℝ) < 1/4 by norm_num) (27*c),
      ht.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ)] with d h h₁ hd
  let L := √(c * Real.log d)
  change 1 ≤ L at h₁
  have hl : L^2 = c * Real.log d := Real.sq_sqrt (mul_nonneg hc.le
    (Real.log_nonneg (by exact_mod_cast hd)))
  have h₂ : 27*L^2 ≤ (d:ℝ)^((1:ℝ)/4) := by rwa [hl,← mul_assoc]
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ 27*L^2) h₂ 2
  rw [← Real.rpow_mul_natCast (by positivity),
    show ((1:ℝ)/4)*(↑(2:ℕ):ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow] at h₃
  have h₄ : L^3 ≤ L^4 := pow_le_pow_right₀ h₁ (by decide)
  change 27*L^3 ≤ √d
  linarith [show 0 ≤ L^4 by positivity]

/-- The lower estimate uses a cap in the specified dimension d. The
upper estimate specializes the dimension-free inequality to the same d. -/
theorem dimensionOrder : DimensionOrderClaim := by
  intro ε c he he' hc
  obtain ⟨a,ha,hlo⟩ := Fixed.lower he'
  obtain ⟨b,_,hb,_,hhi,_⟩ := theorem1.2.1 1 le_rfl
  refine ⟨a * √c,b * √c,by positivity,by positivity,?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp (log_nat_top.const_mul_atTop hc)
  filter_upwards [ht.eventually hlo,ht.eventually hhi,space_for_cap hc,
    eventually_gt_atTop (0:ℕ)] with d hl hu hcap hd
  let L := √(c * Real.log d)
  have hsq : L^2 = c * Real.log d := Real.sq_sqrt (mul_nonneg hc.le
    (Real.log_nonneg (by exact_mod_cast hd)))
  have eq (u : ℝ) : u*√c*√(Real.log d)*(d:ℝ)^(c/8) = u*rate L := by
    rw [rate,hsq, Real.rpow_def_of_pos (by positivity),
      show Real.log d * (c/8) = c*Real.log d/8 by ring]
    unfold L
    rw [Real.sqrt_mul hc.le]
    ring
  rw [eq a, eq b]
  refine ⟨hl d hd hcap,?_⟩
  have hsub : dimensionCost ε c d ≤ sampling ε 1 L :=
    le_iSup_of_le d (le_iSup_of_le hd le_rfl)
  have hm := (theorem1.2.2 ε 1 L he le_rfl (Real.sqrt_nonneg _)).2
  rw [rate,← mul_assoc]
  exact hsub.trans (hm.trans hu)

/-- This includes the boundary c = 8, where the lower estimate grows
faster than every fixed linear budget. -/
theorem linearBudget : LinearBudgetClaim := linear_of_order dimensionOrder

end GaussianTilts.Paper
