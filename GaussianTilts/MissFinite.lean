module

public import GaussianTilts.MissReference

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

variable {b d : ℕ} {R : Fin d → ℝ → ℝ} {v : Space d} {L h t r a ε δ : ℝ}

/-- Accuracy forces the zero-input execution to visit the hidden cap frequently.
Its output can also enter the detectable set, incurring a vanishing extra term. -/
theorem miss_upper (P : Sampler d) (hd : 0 < d)
    (hR : ∀ i, Nearest b (R i)) (hL : 0 < L) (ha : 0 < a)
    (hh : L/4 ≤ h) (hh' : h ≤ 3*L/4)
    (hr : √d + a + 2*L ≤ r) (hr' : r ≤ 2*(√d-a))
    (hz : ∀ᵐ z ∂seedLaw, P.Terminates (zeroOracle d) z)
    (hP : ∀ f, IsInput L f → f 0 = 0 →
      roundedTV R ε f (seedLaw.map (P.out f))) :
    (seedLaw.prod (gaussian d)).real (hits P (hiddenCap h r))ᶜ ≤
      1 - detected L h a + ε + tail (L/24) + radialError a := by
  let F := referenceEvent P R L r
  let H := hits P (hiddenCap h r)
  have hH : MeasurableSet H := hits_measurable P (hiddenCap_measurable d h r)
  have hF := referenceEvent_prob P R hd hL ha hr'
  have hb : ENNReal.ofReal (detected L h a - ε) ≤ (seedLaw.prod (gaussian d)) (H ∪ F) := by
    refine lower_by_sections (hH.union (referenceEvent_ms P R L r)) ?_
    filter_upwards [norm_unitDir_ae hd] with g hg
    let f := capPotential L h r (unitDir g)
    have hi : IsInput L f := cap_lipschitz hL.le hg
    have he : f 0 = 0 := cap_zero (unitDir g) (by linarith only [hL,hh]) L r
    let S := detection R L r (unitDir g)
    have hs : MeasurableSet S := detection_ms _ _ _ _
    have htv := (abs_le.mp (hP f hi he S hs)).1
    have hrp : detected L h a ≤ ((tilt f).map (roundCoordinates R)).real S :=
      detected_probability hR hg hL ha hh hh' hr
    have hprob : detected L h a - ε ≤ (seedLaw.map (P.out f)).real S :=
      by linarith only [htv,hrp]
    refine (ENNReal.ofReal_le_of_le_toReal hprob).trans ?_
    rw [Measure.map_apply (P.out_measurable hi.measurable) hs]
    exact reference_capture P hz R g L h r
  have h₁ := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hb
  change _ ≤ (seedLaw.prod (gaussian d)).real (H ∪ F) at h₁
  have h₂ := h₁.trans (measureReal_union_le _ _)
  change (seedLaw.prod (gaussian d)).real Hᶜ ≤ _
  rw [probReal_compl_eq_one_sub hH]
  linarith only [h₂,hF]

def loss (L h a ε δ : ℝ) :=
  1 - detected L h a + ε + tail (L/24) + 2*radialError a + δ

theorem finite_policy (P : Sampler d) (hd : 0 < d)
    (hR : ∀ i, Nearest b (R i)) (hL : 0 < L) (ha : 0 < a)
    (hh : L/4 ≤ h) (hh' : h ≤ 3*L/4)
    (hr : √d + a + 2*L ≤ r) (ht : h/2 ≤ t) (hc : t*r ≤ h*(√d-a))
    (hb : BoundAt t δ)
    (hz : ∀ᵐ z ∂seedLaw, P.Terminates (zeroOracle d) z)
    (hP : ∀ f, IsInput L f → f 0 = 0 →
      roundedTV R ε f (seedLaw.map (P.out f))) :
    ENNReal.ofReal (-Real.log (loss L h a ε δ) / tail t) ≤ P.cost 1 (zeroOracle d) := by
  by_cases hf : P.cost 1 (zeroOracle d) = ⊤
  · rw [hf]; exact le_top
  have hh₀ : 0 < h := by linarith
  have ht₀ : 0 < t := by linarith
  have hr₀ : 0 ≤ r := by linarith [Real.sqrt_nonneg (d:ℝ)]
  have hr' : r ≤ 2*(√d-a) := by
    apply le_of_mul_le_mul_left _ hh₀
    linarith [mul_le_mul_of_nonneg_right ht hr₀]
  have hm := average_miss P hd hf hh₀ ht₀ ha hc hb
  have hu := miss_upper P hd hR hL ha hh hh' hr hr' hz hP
  have hbound : Real.exp (-((P.cost 1 (zeroOracle d)).toReal * tail t)) ≤ loss L h a ε δ := by
    unfold loss
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hbound
  rw [Real.log_exp] at hlog
  exact ENNReal.ofReal_le_of_le_toReal ((div_le_iff₀ (tail_pos t)).mpr (by linarith))

end GaussianTilts.Miss
