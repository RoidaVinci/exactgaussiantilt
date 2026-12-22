module

public import GaussianTilts.LocalSeries
public import GaussianTilts.LocalIndex

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Integrability and measurability on a fixed dyadic level. The same
initial latent law is used at every descendant of a coarse interval. -/

variable {d i j : ℕ} {β : Type*} [MeasurableSpace β] {ν : Measure β}
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ} {p : Pair d}

def initialCenter (p : Pair d) (i j : ℕ) := center p 0 (ancestor i j)
def proposalCenter (z : Space d) (i : ℕ) := Real.cos (halfWidth d i) • z
def initialPotential (l : Space d → β → ℝ) (i j : ℕ) (p : Pair d) := l (initialCenter p i j)
def currentPotential (l : Space d → β → ℝ) (i : ℕ) (z : Space d) := l (proposalCenter z i)
abbrev latent (ν : Measure β) (l : Space d → β → ℝ) (p : Pair d) (i j : ℕ) :=
  ν.tilted (initialPotential l i j p)

def stageLog (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i : ℕ) :=
  ∫ j, ∫ v, stopLog l δ p i j v ∂latent ν l p i j ∂intervalLaw d i

def stageBound (ν : Measure β) (l l₀ : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i : ℕ) :=
  ∫ j, ∫ v, potential l l₀ δ p i j v ∂latent ν l p i j ∂intervalLaw d i

def interiorLog (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) :=
  ∑ i ∈ Finset.range (lastLevel d+1), stageLog ν l δ p i

@[fun_prop] theorem initialCenter_cont (i j : ℕ) :
    Continuous (fun p : Pair d => initialCenter p i j) := center_cont _ _

@[fun_prop] theorem proposalCenter_cont (i : ℕ) :
    Continuous (fun z : Space d => proposalCenter z i) := by unfold proposalCenter; fun_prop

theorem initialPotential_measurable (hl : Measurable (Function.uncurry l)) (i j : ℕ) :
    Measurable (Function.uncurry (initialPotential l i j)) :=
  hl.comp (((initialCenter_cont i j).measurable.comp measurable_fst).prodMk measurable_snd)

theorem currentPotential_measurable (hl : Measurable (Function.uncurry l)) (i : ℕ) :
    Measurable (Function.uncurry (currentPotential l i)) :=
  hl.comp (((proposalCenter_cont i).measurable.comp measurable_fst).prodMk measurable_snd)

theorem initialCenter_zero (p : Pair d) (j : ℕ) : initialCenter p 0 j = center p 0 j := by
  simp [initialCenter, ancestor]

theorem latent_path (ν : Measure β) (l : Space d → β → ℝ) (p : Pair d)
    {i n : ℕ} (hi : i ≤ n) (j : ℕ) :
    latent ν l p i (pathIndex n j i) = latent ν l p n j := by
  simp only [latent, initialPotential, initialCenter, ancestor_path hi]

theorem latent_even (ν : Measure β) (l : Space d → β → ℝ) (p : Pair d) (i j : ℕ) :
    latent ν l p (i+1) (2*j) = latent ν l p i j := by
  simp only [latent, initialPotential, initialCenter, ancestor_parent, interval_even]

theorem latent_odd (ν : Measure β) (l : Space d → β → ℝ) (p : Pair d) (i j : ℕ) :
    latent ν l p (i+1) (2*j+1) = latent ν l p i j := by
  simp only [latent, initialPotential, initialCenter, ancestor_parent, interval_odd]

theorem stopLog_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ) :
    Measurable (fun x : Pair d × β => stopLog l δ x.1 i j x.2) :=
  (stopMass_measurable hl δ i j).mul (freshLog_measurable hl δ i j)

theorem freshLog_integrable {μ : Measure β} [IsFiniteMeasure μ]
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) (p : Pair d) (i j : ℕ) :
    Integrable (freshLog l δ p i j) μ :=
  integrable_of_le_of_le ((freshLog_measurable hl δ i j).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall (fun v => (freshLog_bounds hl δ p i j v).1))
    (Eventually.of_forall (fun v => (freshLog_bounds hl δ p i j v).2))
    (integrable_const _) (integrable_const _)

theorem stopLog_integrable {μ : Measure β} [IsFiniteMeasure μ]
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) (p : Pair d) (i j : ℕ) :
    Integrable (stopLog l δ p i j) μ := by
  have hm : Measurable (stopLog l δ p i j) :=
    (stopLog_measurable hl δ i j).comp (f := fun v => (p,v)) (measurable_const.prodMk measurable_id)
  refine (freshLog_integrable hl δ p i j).mono hm.aestronglyMeasurable
    (Eventually.of_forall (fun v => ?_))
  rw [stopLog, norm_mul, Real.norm_eq_abs, abs_of_nonneg (stopMass_nonneg _ _ _ _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (stopMass_le_one _ _ _ _ _ _)

namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem arcSlope_measurable (p : Pair d) (i j : ℕ) : Measurable (arcSlope l₀ δ p i j) :=
  ((H.smooth_meas_v _ _).sub (H.smooth_meas_v _ _)).div_const _

theorem arcSlope_integrable {μ : Measure β} [IsFiniteMeasure μ]
    (hd : 0 < d) (hp : inside p) (i j : ℕ) : Integrable (arcSlope l₀ δ p i j) μ := by
  refine Integrable.of_bound (H.arcSlope_measurable p i j).aestronglyMeasurable (radius d)
    (Eventually.of_forall (fun v => ?_))
  rw [Real.norm_eq_abs]
  exact arcSlope_bound H hd hp i j v

theorem potential_integrable {μ : Measure β} [IsFiniteMeasure μ]
    (hd : 0 < d) (hp : inside p) (i j : ℕ) :
    Integrable (potential l l₀ δ p i j) μ := by
  have hr : Measurable (reach l δ p i j) :=
    (reach_measurable H.measurable δ i j).comp (f := fun v => (p,v)) (measurable_const.prodMk measurable_id)
  have hb : Integrable (fun v => bound i (arcSlope l₀ δ p i j v)) μ :=
    ((H.arcSlope_integrable hd hp i j).const_mul _).sub (integrable_const _)
  refine hb.mono (hr.aestronglyMeasurable.mul hb.aestronglyMeasurable)
    (Eventually.of_forall (fun v => ?_))
  rw [potential, norm_mul, Real.norm_eq_abs, abs_of_nonneg (reach_nonneg _ _ _ _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (reach_le_one _ _ _ _ _ _)

theorem latent_probability [IsProbabilityMeasure ν] (p : Pair d) (i j : ℕ) :
    IsProbabilityMeasure (latent ν l p i j) := isProbabilityMeasure_tilted (H.finite _)

end Regular
end GaussianTilts.Local
