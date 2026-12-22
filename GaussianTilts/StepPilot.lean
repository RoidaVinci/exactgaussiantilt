module

public import GaussianTilts.StepGaussian

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Slot (d : ℕ) (Ω : Type*) := Space d × Ω

/-- Pilot tape, including a threshold. The estimates can be arbitrary on failure.
Only the support of the threshold law is needed for the bounds. -/
structure Sensor (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  estimate : Slot d Ω → ℝ
  threshold : Ω → ℝ
  hm : Measurable estimate
  hu : Measurable threshold
  band : ∀ u, threshold u ∈ Set.Icc (0.49:ℝ) 0.51

def Sensor.bad (p : Sensor d Ω) (n : ℝ) (g : Space d → ℝ) (x : Space d) :=
  {u | 1/n^2 < |p.estimate (x,u) - g x|}

def Sensor.accurate (p : Sensor d Ω) (μ : Measure Ω) (n : ℝ) (g : Space d → ℝ) : Prop :=
  ∀ x, μ.real (p.bad n g x) ≤ Real.exp (-(n^2))

def clip (a : ℝ) := min (max a (-1)) 1
def Sensor.A (p : Sensor d Ω) (z : Slot d Ω) := Real.exp (clip (p.estimate z))
def Sensor.request (p : Sensor d Ω) := {z : Slot d Ω | p.threshold z.2 ≤ p.estimate z}
def Sensor.flag (p : Sensor d Ω) := p.request.indicator (fun _ => (1:ℝ))

theorem clip_mem (a : ℝ) : clip a ∈ Set.Icc (-1:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

theorem clip_lip : LipschitzWith 1 clip :=
  ((LipschitzWith.id (α := ℝ)).max_const (-1)).min_const 1

theorem clip_dist (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  simpa [Real.dist_eq] using clip_lip.dist_le_mul x y

theorem clip_near {x : ℝ} (hx : |x| ≤ 1/4) : clip x = x := by
  rw [clip,max_eq_left (by linarith [(abs_le.mp hx).1] : -1 ≤ x),
    min_eq_left (by linarith [(abs_le.mp hx).2] : x ≤ 1)]

namespace Sensor
variable (p : Sensor d Ω)

theorem bad_meas (n : ℝ) (g : Space d → ℝ) (x : Space d) : MeasurableSet (p.bad n g x) :=
  measurableSet_lt measurable_const
    ((p.hm.comp (measurable_const.prodMk measurable_id)).sub_const _).abs

theorem request_meas : MeasurableSet p.request :=
  measurableSet_le (p.hu.comp measurable_snd) p.hm

theorem flag_meas : Measurable p.flag := measurable_const.indicator p.request_meas
theorem flag_nonneg (z : Slot d Ω) : 0 ≤ p.flag z :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _
theorem flag_le (z : Slot d Ω) : p.flag z ≤ 1 := by
  by_cases h : z ∈ p.request <;> simp [flag,h]

theorem A_meas : Measurable p.A := (clip_lip.continuous.measurable.comp p.hm).exp
theorem A_pos (z : Slot d Ω) : 0 < p.A z := Real.exp_pos _
theorem A_lower (z : Slot d Ω) : Real.exp (-1) ≤ p.A z :=
  Real.exp_le_exp.mpr (clip_mem _).1
theorem A_upper (z : Slot d Ω) : p.A z ≤ Real.exp 1 :=
  Real.exp_le_exp.mpr (clip_mem _).2

theorem A_integrable (P : Measure (Slot d Ω)) [IsFiniteMeasure P] : Integrable p.A P :=
  Integrable.of_bound p.A_meas.aestronglyMeasurable (Real.exp 1) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (p.A_pos _)]
    exact p.A_upper z)

theorem A_near {x : Space d} {u : Ω} (hx : |g x| ≤ 1/4) (hu : u ∉ p.bad n g x) :
    |p.A (x,u) - Real.exp (g x)| ≤ Real.exp 1 * (1/n^2) := by
  have h₁ : |p.estimate (x,u) - g x| ≤ 1/n^2 := not_lt.mp hu
  have h₂ := (clip_dist _ _).trans h₁
  rw [clip_near hx] at h₂
  rw [A, ← Real.dist_eq]
  exact (Interpolation.exp_dist (clip_mem _).2
    (by linarith [(abs_le.mp hx).2] : g x ≤ 1)).trans
      (mul_le_mul_of_nonneg_left (by rwa [Real.dist_eq]) (Real.exp_pos _).le)

theorem A_far (z : Slot d Ω) (b : ℝ) :
    |p.A z - Real.exp b| ≤ 2 * Real.exp (1 + |b|) := by
  have h₁ := (p.A_upper z).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (abs_nonneg b)))
  have h₂ := Real.exp_le_exp.mpr ((le_abs_self b).trans
    (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)))
  exact abs_le.mpr ⟨by linarith [p.A_pos z], by linarith [Real.exp_pos b]⟩

theorem no_request {x : Space d} {u : Ω} (hn : 24 ≤ n) (hx : |g x| ≤ 1/4)
    (hu : u ∉ p.bad n g x) : (x,u) ∉ p.request := by
  have h₁ : |p.estimate (x,u) - g x| ≤ 1/n^2 := not_lt.mp hu
  have h₂ : 1/n^2 ≤ 1/100 := by
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    nlinarith
  change ¬ p.threshold u ≤ p.estimate (x,u)
  linarith [(p.band u).1, (abs_le.mp h₁).2, (abs_le.mp hx).2]

theorem must_request {x : Space d} {u : Ω} (hn : 24 ≤ n) (hx : 1 < g x)
    (hu : u ∉ p.bad n g x) : (x,u) ∈ p.request := by
  have h₁ : |p.estimate (x,u) - g x| ≤ 1/n^2 := not_lt.mp hu
  have h₂ : 1/n^2 ≤ 1/100 := by
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    nlinarith
  change p.threshold u ≤ p.estimate (x,u)
  linarith [(p.band u).2, (abs_le.mp h₁).1]

end Sensor

/-- The difference of two estimates inherits the stated pilot guarantee.
This uses only marginal error probabilities, so it covers independent draws. -/
theorem pilot_pair_bound {F G : Ω → ℝ} {a b : ℝ}
    (hF : μ.real {u | 1/(2*n^2) < |F u - a|} ≤ Real.exp (-(n^2))/2)
    (hG : μ.real {u | 1/(2*n^2) < |G u - b|} ≤ Real.exp (-(n^2))/2) :
    μ.real {u | 1/n^2 < |(F u - G u) - (a-b)|} ≤ Real.exp (-(n^2)) := by
  let S := {u | 1/(2*n^2) < |F u - a|}
  let T := {u | 1/(2*n^2) < |G u - b|}
  have hst : {u | 1/n^2 < |(F u - G u) - (a-b)|} ⊆ S ∪ T := by
    intro u hu
    by_contra hc
    have hf := not_lt.mp (show ¬ 1/(2*n^2) < |F u - a| from fun hx => hc (Or.inl hx))
    have hg := not_lt.mp (show ¬ 1/(2*n^2) < |G u - b| from fun hx => hc (Or.inr hx))
    refine (not_lt.mpr (show |(F u - G u) - (a-b)| ≤ 1/n^2 from ?_)) hu
    rw [show 1/n^2 = 1/(2*n^2)+1/(2*n^2) by ring]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hf).1,(abs_le.mp hg).2],
      by linarith [(abs_le.mp hf).2,(abs_le.mp hg).1]⟩
  exact (measureReal_mono hst).trans ((measureReal_union_le _ _).trans
    ((add_le_add hF hG).trans_eq (by ring)))

end Step
end GaussianTilts
