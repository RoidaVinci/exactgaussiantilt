module

public import GaussianTilts.PoolGateLaw
public import GaussianTilts.BalancedRouteMap

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Ledger

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

def active (f : E d → ℝ) := (poolLaw d).restrict {z | high f z}

theorem active_eq (hf : Measurable f) (g : Pool d → ℝ≥0∞) :
    (∫⁻ z, g z ∂active f) = ∫⁻ z, if high f z then g z else 0 ∂poolLaw d := by
  rw [active,← lintegral_indicator (high_meas hf)]
  exact lintegral_congr fun z => by by_cases h : high f z <;> simp [indicator,h]

theorem s_m (M : Data d F R) (z : Pool d) : Measurable (M.S z) :=
  M.measurableS.comp (measurable_const.prodMk measurable_id)

theorem c_m (M : Data d F R) (z : Pool d) : Measurable (M.c z) :=
  M.measurableC.comp (measurable_const.prodMk measurable_id)

theorem good (h : Implements D f M μ ν) (z : Pool d) (hz : high f z) :
    Plan.Good μ (M.S z) (residual f z) where
  t := (sub_pos.mpr (exp_lt_exp.mpr hz)).trans_le (le_max_left _ _)
  pos := fun t => lt_of_lt_of_le (by norm_num : (0:ℝ)<4.65) (M.floor z t)
  ms := s_m M z
  int := h.integrable z
  logInt := h.logIntegrable z
  lower := h.logLower z hz

def exposure (p : Plan) (M : Data d F R) (f : E d → ℝ) (μ : Measure F) (j k : ℕ) :=
  ∫⁻ z, p.additional j μ (residual f z) (M.S z) (M.c z) k ∂active f

def unit (M : Data d F R) (μ : Measure F) (w : Pool d → ℝ≥0∞) (k : ℕ) (z : Pool d) :=
  w z * Plan.expense μ (M.c z) k

theorem unit_m [IsProbabilityMeasure μ] (M : Data d F R) (k : ℕ) :
    Measurable (unit M μ (M.L₈ μ) k) :=
  M.measurableS.ennreal_ofReal.lintegral_prod_right'.mul
    (Plan.expense_m M.measurableC k).lintegral_prod_right'

theorem unit_eq (M : Data d F R) (μ : Measure F) (w : Pool d → ℝ≥0∞) (k : ℕ)
    (hf : Measurable f) :
    (∫⁻ z, unit M μ w k z ∂active f) = M.additional f μ w k := active_eq hf _

def bills (p : Plan) (M : Data d F R) (f : E d → ℝ) (μ : Measure F) (j : ℕ) :=
  if p.pair j then M.L₂ f μ p.a else M.L₈ μ

theorem bills_eq [IsProbabilityMeasure μ] (p : Plan) (h : Implements D f M μ ν)
    (hj : j ≠ 0) (z : Pool d) (hz : high f z) :
    p.weightedChance j (residual f z) (M.S z) μ = bills p M f μ j z := by
  unfold bills
  split
  · rename_i he
    exact p.chance_pair (good h z hz) hj he
  · rename_i he
    exact p.chance_full μ _ _ hj he

theorem bills_bound (hw : M.Within f μ ν p b) (j : ℕ) :
    M.additional f μ (bills p M f μ j) 1 ≤
      ENNReal.ofReal (if p.pair j then b.B₂ else b.B₈) := by
  by_cases h : p.pair j
  · simp only [bills,h,ite_true]
    exact hw.paired
  · simp only [bills,h]
    exact hw.full

variable [IsProbabilityMeasure μ]

theorem initial (hf : Measurable f) (h : Implements D f M μ ν)
    (hw : M.Within f μ ν p b) : exposure p M f μ 0 1 ≤ ENNReal.ofReal (b.extra p 0) := by
  have he : exposure p M f μ 0 1 = (p.size 0:ℝ≥0∞) *
      M.additional f μ (M.L₁ f μ p.a) 1 := by
    rw [exposure,← unit_eq M _ _ _ hf,← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    apply setLIntegral_congr_fun (high_meas hf)
    intro z hz
    have hg := good h z hz
    dsimp only
    rw [p.extra_first 0 hg (c_m M z),ite_eq_left rfl,zero_add,p.chance_start μ _ hg.pos]
    rfl
  rw [he,Budget.extra,ite_eq_left rfl,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  exact mul_le_mul' le_rfl hw.first

theorem positive (hf : Measurable f) (h : Implements D f M μ ν)
    (hw : M.Within f μ ν p b) (hj : j ≠ 0) :
    exposure p M f μ j 1 ≤ ENNReal.ofReal (b.extra p j) := by
  have he : exposure p M f μ j 1 = M.additional f μ (M.L₈ μ) 1 +
      (p.size j:ℝ≥0∞) * M.additional f μ (bills p M f μ j) 1 := by
    rw [exposure,← unit_eq M _ _ _ hf,← unit_eq M _ _ _ hf,
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
      ← lintegral_add_left (unit_m M 1)]
    apply setLIntegral_congr_fun (high_meas hf)
    intro z hz
    dsimp only
    rw [p.extra_first j (good h z hz) (c_m M z),ite_eq_right hj,bills_eq p h hj z hz]
    rfl
  have hn : 0 ≤ if p.pair j then b.B₂ else b.B₈ := by
    split
    · exact b.posB₂
    · exact b.posB₈
  rw [he,Budget.extra,ite_eq_right hj,
    ENNReal.ofReal_add b.posB₈ (mul_nonneg (Nat.cast_nonneg _) hn),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact add_le_add hw.full (mul_le_mul' le_rfl (bills_bound hw j))

theorem first (hf : Measurable f) (h : Implements D f M μ ν)
    (hw : M.Within f μ ν p b) (j : ℕ) :
    exposure p M f μ j 1 ≤ ENNReal.ofReal (b.extra p j) := by
  by_cases hj : j = 0
  · subst j
    exact initial hf h hw
  · exact positive hf h hw hj

theorem second (hf : Measurable f) (hw : M.Within f μ ν p b) (j : ℕ) :
    exposure p M f μ j 2 ≤
      2 * (1+(p.size j:ℝ≥0∞)^2) * ENNReal.ofReal b.C := by
  refine le_trans ?_ (mul_le_mul' le_rfl hw.secondFull)
  rw [← unit_eq M _ _ _ hf,← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono fun z => p.extra_second j (residual f z) μ (s_m M z) (c_m M z)

end Ledger

end GaussianTilts.Paper.Balanced.Wrapper
