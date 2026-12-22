module

public import GaussianTilts.PoolBoardCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Latency (flag flag_m flag_yes flag_no toss_mass)

namespace Plan
variable {p : Plan} {j : ℕ} {T s : ℝ} {F : Type} [MeasurableSpace F]
    {μ : Measure F} [IsProbabilityMeasure μ] {Y : F → ℝ} {c : F → ℕ}

def upgrade (p : Plan) (j : ℕ) (T s : ℝ) (Y : F → ℝ) (c : F → ℕ)
    (u : p.Board j F) :=
  (p.used j T s Y).indicator (fun t => p.allCost j c t.1.2) u

theorem upgrade_m (p : Plan) (j : ℕ) (T s : ℝ) (hy : Measurable Y) (hc : Measurable c) :
    Measurable (p.upgrade j T s Y c) :=
  ((allCost_meas p j hc).comp measurable_fst.snd).indicator
    (pass_m measurable_const measurable_const (hy.comp measurable_snd) measurable_id)

omit [MeasurableSpace F] in
theorem upgrade_eq (p : Plan) (j : ℕ) (T s : ℝ) (Y : F → ℝ) (c : F → ℕ)
    (u : p.Board j F) :
    (p.upgrade j T s Y c u:ℝ≥0∞) = flag (p.pass j T s Y u) * p.allCost j c u.1.2 := by
  unfold upgrade
  by_cases h : p.pass j T s Y u
  · rw [indicator_of_mem (show u ∈ p.used j T s Y from h),flag_yes h,one_mul]
  · rw [indicator_of_notMem (show u ∉ p.used j T s Y from h),flag_no h,zero_mul,
      Nat.cast_zero]

def chance (p : Plan) (j : ℕ) (T s : ℝ) (Y : F → ℝ) (μ : Measure F) :=
  ∫⁻ x, ENNReal.ofReal (p.keep j T s (Y x)) ∂μ

theorem upgrade_cost (p : Plan) (j : ℕ) (g : Good μ Y T)
    (hs : 0 < s) (hc : Measurable c) :
    (∫⁻ u, (p.upgrade j T s Y c u:ℝ≥0∞) ∂p.levelLaw j μ) =
      p.chance j T s Y μ * ((p.size j:ℝ≥0∞)*expense μ c 1) := by
  have h (v : F × (p.Slot j → F)) :
      (∫⁻ w, (p.upgrade j T s Y c (v,w):ℝ≥0∞) ∂uniforms) =
        ENNReal.ofReal (p.keep j T s (Y v.1)) * p.allCost j c v.2 := by
    simp_rw [upgrade_eq]
    rw [lintegral_mul_const' _ _ (ENNReal.natCast_ne_top _)]
    have hf : Measurable (fun t : unitInterval => flag ((t:ℝ) ≤ p.keep j T s (Y v.1))) :=
      flag_m (measurableSet_le measurable_subtypeVal measurable_const)
    exact congrArg (· * _) ((measurePreserving_fst.lintegral_comp hf).trans
      (toss_mass (p.keep_valid _ g.t hs (g.pos _))))
  rw [levelLaw,lintegral_prod _ (nat_m (upgrade_m p j T s g.ms hc)).aemeasurable]
  simp_rw [h]
  rw [← allCost_first μ p j hc]
  exact lintegral_prod_mul
    ((p.keep_m j measurable_const measurable_const g.ms).ennreal_ofReal.aemeasurable)
    (nat_m (allCost_meas p j hc)).aemeasurable

theorem cost_first (p : Plan) (j : ℕ) (g : Good μ Y T) (hs : 0 < s)
    (hc : Measurable c) :
    expense (p.levelLaw j μ) (p.work j T s Y c) 1 =
      (if j=0 then 0 else expense μ c 1) +
        p.chance j T s Y μ * ((p.size j:ℝ≥0∞)*expense μ c 1) := by
  have h : (∫⁻ u, (one j (c u.1.1):ℝ≥0∞) ∂p.levelLaw j μ) =
      (if j=0 then 0 else expense μ c 1) := by
    by_cases he : j=0
    · simp [he,one]
    · simp only [one,he,ite_false,expense_one]
      exact (measurePreserving_fst.comp measurePreserving_fst).lintegral_comp (nat_m hc)
  have hm : Measurable (fun u : p.Board j F => (one j (c u.1.1):ℝ≥0∞)) :=
    nat_m ((measurable_of_countable _).comp (hc.comp measurable_fst.fst))
  rw [expense_one]
  simp only [work,Nat.cast_add]
  rw [lintegral_add_left hm,h]
  exact congrArg (_+·) (upgrade_cost p j g hs hc)

def weightedChance (p : Plan) (j : ℕ) (T : ℝ) (Y : F → ℝ) (μ : Measure F) :=
  ∫⁻ x, ENNReal.ofReal (Y x) * p.chance j T (Y x) Y μ ∂μ

def volumeScore (μ : Measure F) (Y : F → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (Y x) ∂μ

def additional (p : Plan) (j : ℕ) (μ : Measure F) (T : ℝ)
    (Y : F → ℝ) (c : F → ℕ) (k : ℕ) :=
  ∫⁻ x, ENNReal.ofReal (Y x) * expense (p.levelLaw j μ) (p.work j T (Y x) Y c) k ∂μ

theorem extra_first (p : Plan) (j : ℕ) (g : Good μ Y T) (hc : Measurable c) :
    p.additional j μ T Y c 1 =
      (if j=0 then 0 else volumeScore μ Y * expense μ c 1) +
      (p.size j:ℝ≥0∞) * (p.weightedChance j T Y μ * expense μ c 1) := by
  have hq : Measurable (fun x => p.chance j T (Y x) Y μ) :=
    ((p.keep_m j measurable_const (g.ms.comp measurable_fst)
      (g.ms.comp measurable_snd)).ennreal_ofReal).lintegral_prod_right'
  have he (x : F) := p.cost_first j g (g.pos x) hc
  unfold additional
  simp_rw [he,mul_add,← mul_assoc]
  rw [lintegral_add_left (g.ms.ennreal_ofReal.fun_mul measurable_const),
    lintegral_mul_const _ g.ms.ennreal_ofReal,
    lintegral_mul_const _ ((g.ms.ennreal_ofReal.fun_mul hq).fun_mul measurable_const),
    lintegral_mul_const _ (g.ms.ennreal_ofReal.fun_mul hq)]
  unfold weightedChance volumeScore
  split <;> ring

theorem extra_second (p : Plan) (j : ℕ) (T : ℝ) (μ : Measure F) [IsProbabilityMeasure μ]
    (hy : Measurable Y) (hc : Measurable c) :
    p.additional j μ T Y c 2 ≤
    (2 * (1+(p.size j:ℝ≥0∞)^2)) * (volumeScore μ Y * expense μ c 2) := by
  have h := lintegral_mono (μ:=μ) fun x => mul_le_mul'
    (le_refl (ENNReal.ofReal (Y x))) (cost_second p j T (Y x) Y μ hc)
  refine h.trans_eq ?_
  rw [lintegral_mul_const _ hy.ennreal_ofReal,volumeScore]
  ring

end Plan

end GaussianTilts.Paper.Balanced.Wrapper
