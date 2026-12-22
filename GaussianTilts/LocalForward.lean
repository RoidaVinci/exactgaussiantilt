module

public import GaussianTilts.LocalInteriorWork
public import GaussianTilts.LocalExterior

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Forward score, work and the logarithmic guarantee for every endpoint.
The exterior test is decided before sampling any latent or test variables. -/

open scoped Classical
variable {d : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

theorem energy_measurable (ν : Measure β) [SFinite ν]
    (hl : Measurable (Function.uncurry l)) : Measurable (fun x => energy ν (l x)) :=
  hl.exp.stronglyMeasurable.integral_prod_right'.measurable.log

theorem normalizedLog_measurable (ν : Measure β) [SFinite ν]
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (normalizedLog ν l δ) :=
  ((energy_measurable ν hl).sub measurable_const).div_const _

namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem energy_growth (x : Space d) :
    |energy ν (l x)| ≤ ‖x‖ + (|energy ν (l 0)| + 2*ξ) := by
  have h := H.energy_lip x 0
  rw [dist_zero_right] at h
  linarith [abs_sub_abs_le_abs_sub (energy ν (l x)) (energy ν (l 0)),
    mul_le_of_le_one_left (norm_nonneg x) H.δle]

theorem energy_integrable : Integrable (fun x => energy ν (l x)) (gaussian d) := by
  have hI := (IsGaussian.integrable_id (μ := gaussian d)).norm
  refine (hI.add (integrable_const (|energy ν (l 0)|+2*ξ))).mono'
    (energy_measurable ν H.measurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact H.energy_growth x

theorem energy_integrable_exp : Integrable (fun x => Real.exp (energy ν (l x))) (gaussian d) := by
  have hn : IsInput 1 (fun x : Space d => ‖x‖) := by
    simpa only [IsInput, Real.toNNReal_one] using (lipschitzWith_one_norm (E := Space d))
  refine exp_integrable_of_close (b := |energy ν (l 0)|+2*ξ) hn.integrable_exp
    (energy_measurable ν H.measurable) (fun x => ?_)
  linarith [H.energy_growth x, le_abs_self (energy ν (l x))]

end Regular

namespace Source
variable (D : Source d β T)

def forwardScore (l : Space d → β → ℝ) (δ : ℝ) (x : Space d) (t : ForwardTape d T) :=
  if inside (x,t.1) then D.interiorScore l δ (x,t.1) t.2 else broadScore (x,t.1)

def forwardLatentWork (x : Space d) (t : ForwardTape d T) :=
  if inside (x,t.1) then D.pointWork (x,t.1) t.2 else 0

def forwardOtherWork (l : Space d → β → ℝ) (δ : ℝ) (x : Space d) (t : ForwardTape d T) :=
  if inside (x,t.1) then workCap (D.interiorLevel l δ (x,t.1) t.2) else 0

def forwardWork (l : Space d → β → ℝ) (δ : ℝ) (x : Space d) (t : ForwardTape d T) :=
  D.forwardLatentWork x t + D.forwardOtherWork l δ x t

theorem forwardScore_pos (l : Space d → β → ℝ) (δ : ℝ) (x : Space d) (t : ForwardTape d T) :
    0 < D.forwardScore l δ x t := by
  rw [forwardScore]
  split
  · exact D.interiorScore_pos _ _ _ _
  · exact broadScore_pos _

theorem forwardScore_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (Function.uncurry (D.forwardScore l δ)) := by
  have hp : Measurable (fun z : Space d × ForwardTape d T => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  exact Measurable.ite (hp (inside_measurable d))
    (D.interiorScore_measurable hl δ hp measurable_snd.snd) (broadScore_measurable.comp hp)

theorem forwardLatentWork_measurable :
    Measurable (Function.uncurry D.forwardLatentWork) := by
  have hp : Measurable (fun z : Space d × ForwardTape d T => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  exact Measurable.ite (hp (inside_measurable d))
    (D.pointWork_measurable hp measurable_snd.snd) measurable_const

theorem forwardOtherWork_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (Function.uncurry (D.forwardOtherWork l δ)) := by
  have hp : Measurable (fun z : Space d × ForwardTape d T => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  exact Measurable.ite (hp (inside_measurable d))
    ((show Measurable workCap from Measurable.of_discrete).comp
      (D.interiorLevel_measurable hl δ hp measurable_snd.snd)) measurable_const

theorem forwardWork_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (Function.uncurry (D.forwardWork l δ)) :=
  D.forwardLatentWork_measurable.add (D.forwardOtherWork_measurable hl δ)

theorem forwardLog_integrable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (x : Space d) :
    Integrable (fun t => Real.log (D.forwardScore l δ x t)) (forwardLaw d μ) := by
  have hm : Measurable (D.forwardScore l δ x) :=
    (D.forwardScore_measurable hl δ).comp (f := fun t => (x,t))
      (measurable_const.prodMk measurable_id)
  have hi := ((broadScore_integrable x).norm.comp_fst (interiorLaw d μ)).add
    (integrable_const (logBox d))
  refine hi.mono' hm.log.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [forwardScore, Pi.add_apply]
  split
  · rw [Real.norm_eq_abs]
    exact (D.interiorLog_bound _ _ _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
  · exact le_add_of_nonneg_right (logBox_nonneg d)

variable {D}

theorem forwardLog_lower (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (x : Space d) :
    normalizedLog ν l δ x - logCost ≤
      ∫ t, Real.log (D.forwardScore l δ x t) ∂forwardLaw d μ := by
  have hI := D.forwardLog_integrable (μ := μ) H.measurable δ x
  rw [integral_prod _ hI]
  let F := fun u => energy ν (l u)
  have hJ : Integrable (fun y => (F x - F y)/δ - logCost) (gaussian d) :=
    (((integrable_const _).sub H.energy_integrable).div_const _).sub (integrable_const _)
  refine le_trans ?_ (integral_mono hJ hI.integral_prod_left ?_)
  · rw [integral_sub (f := fun y => (F x - F y)/δ)
      (((integrable_const _).sub H.energy_integrable).div_const _) (integrable_const _),
      integral_div, integral_sub (integrable_const _) H.energy_integrable]
    simp only [integral_const, probReal_univ, one_smul]
    exact sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_left
      (mean_le_log_moment H.energy_integrable H.energy_integrable_exp) (F x)) H.δpos.le) _
  · intro y
    by_cases hp : inside (x,y)
    · simp only [forwardScore, ite_eq_left hp]
      exact interiorLog_lower hd H hξ hD hp
    · simp only [forwardScore, ite_eq_right hp, integral_const, probReal_univ, one_smul]
      exact (sub_le_self _ logCost_pos.le).trans (H.exterior_log hd hξ hp)

end Source
end GaussianTilts.Local
