module

public import GaussianTilts.PoolLevel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Latency (flag flag_m flag_and flag_yes flag_no flag_mul_integral toss_mass)

namespace Plan

theorem two_uniforms {a b : ℝ} (ha : ValidTest a) (hb : ValidTest b) :
    (∫⁻ u, flag ((u.1:ℝ) ≤ a ∧ (u.2:ℝ) ≤ b) ∂uniforms) =
      ENNReal.ofReal a * ENNReal.ofReal b := by
  have hm : Measurable (fun u : unitInterval × unitInterval =>
      flag ((u.1:ℝ) ≤ a ∧ (u.2:ℝ) ≤ b)) :=
    flag_m ((measurableSet_le (measurable_subtypeVal.comp measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_subtypeVal.comp measurable_snd) measurable_const))
  rw [uniforms,lintegral_prod _ hm.aemeasurable]
  simp_rw [flag_and,flag_mul_integral,toss_mass hb]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,toss_mass ha]

namespace Valid
variable {p : Plan} {j : ℕ} {T s : ℝ} {F : Type} [MeasurableSpace F]
    {μ : Measure F} [IsProbabilityMeasure μ] {Y : F → ℝ}

theorem win_meas (hp : p.Valid) (j : ℕ) (T s : ℝ) (hy : Measurable Y) :
    MeasurableSet {u | hp.win j T s Y u} :=
  hp.win_m measurable_const measurable_const (hy.comp measurable_snd) measurable_id

omit [IsProbabilityMeasure μ] in
set_option maxHeartbeats 500000 in
theorem win_mass (hp : p.Valid) (g : Good μ Y T) (j : ℕ) (hs : 0 < s) :
    (∫⁻ u, flag (hp.win j T s Y u) ∂p.levelLaw j μ) =
      ∫⁻ v, ENNReal.ofReal (p.keep j T s (Y v.1)) *
        ENNReal.ofReal (hp.finish T j (hp.fill j s (Y v.1) (p.sample j Y v.2)))
        ∂μ.prod (p.law j μ) := by
  rw [levelLaw,lintegral_prod _ (flag_m (hp.win_meas j T s g.ms)).aemeasurable]
  refine lintegral_congr fun v => ?_
  have hn := hp.fill_pos j (x:=p.sample j Y v.2) hs (g.pos v.1) (fun i => g.pos (v.2 i))
  exact two_uniforms (p.keep_valid j g.t hs (g.pos v.1)) (hp.finish_valid g.t hn).1

omit [IsProbabilityMeasure μ] in
theorem conditional_win (hp : p.Valid) (g : Good μ Y T) (j : ℕ) (x : F) :
    ENNReal.ofReal (Y x) * (∫⁻ u, flag (hp.win j T (Y x) Y u) ∂p.levelLaw j μ) =
      ∫⁻ v, ENNReal.ofReal (hp.paid T j (p.sample j Y (hp.fill j x v.1 v.2)))
        ∂μ.prod (p.law j μ) := by
  rw [hp.win_mass g j (g.pos x),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  have hk := (p.keep_valid j g.t (g.pos x) (g.pos v.1)).1
  rw [hp.fill_sample,paid,hp.available_fill,← mul_assoc,← ENNReal.ofReal_mul (g.pos x).le,
    ← ENNReal.ofReal_mul (mul_nonneg (g.pos x).le hk)]

theorem level_identity (hp : p.Valid) (g : Good μ Y T) (j : ℕ) :
    ENNReal.ofReal (p.W j) *
      (∫⁻ x, ENNReal.ofReal (Y x) *
        (∫⁻ u, flag (hp.win j T (Y x) Y u) ∂p.levelLaw j μ) ∂μ) =
      ENNReal.ofReal T * ENNReal.ofReal (p.amount μ Y T j) := by
  have hm : Measurable (fun t => ENNReal.ofReal (hp.paid T j (p.sample j Y t))) :=
    (hp.paid_m measurable_const (p.sample_m j g.ms)).ennreal_ofReal
  have he := hp.paid_integral g j
  rw [← (hp.fill_law j μ).lintegral_comp hm] at he
  have hf : Measurable (fun z : F × F × (p.Slot j → F) =>
      ENNReal.ofReal (hp.paid T j (p.sample j Y (hp.fill j z.1 z.2.1 z.2.2)))) :=
    hm.comp (hp.fill_law j μ).measurable
  rw [lintegral_prod _ hf.aemeasurable] at he
  refine Eq.trans ?_ he
  exact congrArg (_ * ·) (lintegral_congr (hp.conditional_win g j))

/-- With the mark drawn under its score-biased law, all dyadic levels
recover precisely the residual mass at the given pool. -/
theorem all_levels (hp : p.Valid) (g : Good μ Y T) :
    (∑' j, ENNReal.ofReal (p.W j) *
      (∫⁻ x, ENNReal.ofReal (Y x) *
        (∫⁻ u, flag (hp.win j T (Y x) Y u) ∂p.levelLaw j μ) ∂μ)) =
      ENNReal.ofReal T := by
  simp_rw [hp.level_identity g]
  rw [ENNReal.tsum_mul_left,amount_total hp g,mul_one]

end Valid
end Plan

end GaussianTilts.Paper.Balanced.Wrapper
