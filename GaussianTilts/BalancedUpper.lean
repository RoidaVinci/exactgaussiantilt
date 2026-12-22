module

public import GaussianTilts.BalancedProfile
public import GaussianTilts.MissShift

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

/-- Upper tail tests are increasing even for a law with atoms. -/
def above (h x : ℝ) : ℝ := if h < x then 1 else 0

theorem above_mono (h : ℝ) : Monotone (above h) := by
  intro x y hxy
  unfold above
  split_ifs <;> linarith

theorem above_measurable (h : ℝ) : Measurable (above h) := (above_mono h).measurable

theorem above_bounds (h x : ℝ) : 0 ≤ above h x ∧ above h x ≤ 1 := by
  unfold above
  split <;> simp

theorem integrable_unit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ :=
  (integrable_const 1).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2)

theorem above_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (h : ℝ) :
    Integrable (fun x => above h (f x)) μ :=
  integrable_unit ((above_measurable h).comp hf) fun _ => above_bounds _ _

theorem integral_above (h : ℝ) : (∫ x, above h x ∂seedLaw) = survival h := by
  have he : above h = (Ioi h).indicator (1 : ℝ → ℝ) := by
    ext x
    simp [above,Set.indicator_apply]
  rw [he,integral_indicator_one measurableSet_Ioi]
  rfl

theorem survival_strict : StrictAnti survival := by
  intro x y hxy
  change tail y < tail x
  rw [tail_eq,tail_eq]
  exact sub_lt_sub_left (phi_strict hxy) 1

namespace Profile

variable {n : ℕ} {ε : Word n} {l : ℝ} (p : Profile ε l)

theorem integrable (hn : 0 < n) : Integrable p.w seedLaw := by
  simpa only [mul_one] using p.integrable_product hn (integrable_const (1:ℝ))

theorem heavier (hn : 0 < n) (z : ℝ) :
    survival z ≤ ∫ x, above z (p.T x) ∂seedLaw := by
  rw [p.transfer (above_measurable z), ← integral_above]
  have hi : Integrable (above z) seedLaw := above_integrable measurable_id _
  have hp := p.integrable_product hn hi
  rcases le_total 1 (p.w z) with hw|hw
  · refine integral_mono hi hp fun x => ?_
    unfold above
    split
    · simpa using hw.trans (p.increasing (le_of_lt (by assumption)))
    · simp
  · have hw' := p.integrable hn
    have h : (∫ x, above z x + (p.w x - 1) ∂seedLaw) ≤
        ∫ x, p.w x * above z x ∂seedLaw := by
      refine integral_mono (show Integrable (fun x => above z x + (p.w x - 1)) seedLaw
        from hi.add (hw'.sub (integrable_const _))) hp fun x => ?_
      unfold above
      split
      · linarith
      · linarith [(p.increasing (le_of_not_gt (by assumption))).trans hw]
    rw [integral_add hi (hw'.sub' (integrable_const _)), integral_sub hw' (integrable_const _),
      p.mass hn] at h
    simpa using h

theorem moved (hn : 0 < n) (z : ℝ) : z ≤ p.T z := by
  by_contra! h
  have hx : (∫ x, above (p.T z) (p.T x) ∂seedLaw) ≤ ∫ x, above z x ∂seedLaw := by
    refine integral_mono (above_integrable p.lip.continuous.measurable _)
      (above_integrable measurable_id _) fun x => ?_
    unfold above
    split_ifs with hx hx hx
    · exact le_rfl
    · exact ((p.up (le_of_not_gt hx)).not_gt (by assumption)).elim
    · exact zero_le_one
    · exact le_rfl
  rw [integral_above] at hx
  exact (survival_strict h).not_ge ((p.heavier hn _).trans hx)

end Profile

end GaussianTilts.Paper.Balanced
