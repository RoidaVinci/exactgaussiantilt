module

public import GaussianTilts.BalancedDrift
public import GaussianTilts.Normal
public import GaussianTilts.TransportQuantiles

@[expose] public section

/-! A one-dimensional normal coordinate for the ideal likelihood.
The contraction is taken from Caffarelli. Its displacement sign and
its mean bounds are proved here. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

theorem seed_std : stdGaussian ℝ = seedLaw := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian ℝ) (ContinuousLinearMap.id ℝ ℝ)
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian,ContinuousLinearMap.norm_id] at h
  simpa [seedLaw] using h

theorem seed_integrable {K : ℝ≥0} {q : ℝ → ℝ} (hq : LipschitzWith K q) :
    Integrable q seedLaw := by
  rw [← seed_std]
  exact lipschitz_integrable hq

theorem phi_strict : StrictMono Phi := by
  rw [show Phi = cdf seedLaw from (funext (cdf_eq_real seedLaw)).symm]
  exact Transport.cdf_strict Transport.ac_seedLaw

variable {n : ℕ} {ε : Word n} {l : ℝ}

structure Profile (ε : Word n) (l : ℝ) where
  r : ℝ → ℝ
  mono : Monotone r
  cont : Continuous r
  law : seedLaw.map (fun x => exp (r x)) = (stdGaussian (E (2*n))).map (likelihood ε l)
  T : ℝ → ℝ
  up : Monotone T
  lip : LipschitzWith 1 T
  push : seedLaw.map T = seedLaw.withDensity (fun x => ENNReal.ofReal (exp (r x)))

theorem profile_exists (rearrange : Ehrhard) (contract : Caffarelli)
    (hn : 0 < n) (ε : Word n) (l : ℝ) : Nonempty (Profile ε l) := by
  obtain ⟨r,hm,hr,hmap,hconc⟩ := rearrange _ _ _ (log_likelihood_lip hn ε l)
  have hr' := hr.continuous
  have hexp : seedLaw.map (fun x => exp (r x)) =
      (stdGaussian (E (2*n))).map (likelihood ε l) := by
    change (gaussianReal 0 1).map (exp ∘ r) = _
    rw [← Measure.map_map Real.measurable_exp hr'.measurable,hmap,
      Measure.map_map Real.measurable_exp (log_likelihood_lip hn ε l).continuous.measurable]
    simp [Function.comp_def,exp_log (likelihood_pos _ _ _)]
  have hi : Integrable (fun x => exp (r x)) seedLaw := by
    have hu : Integrable id (seedLaw.map (fun x => exp (r x))) := by
      rw [hexp,integrable_map_measure measurable_id.aestronglyMeasurable
        (likelihood_lip hn ε l).continuous.aemeasurable]
      exact likelihood_integrable hn ε l
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
        hr'.rexp.aemeasurable).mp hu
  have hm' : (∫ x, exp (r x) ∂seedLaw) = 1 := by
    have hu := congrArg (fun μ => ∫ x, id x ∂μ) hexp
    rw [integral_map hr'.rexp.aemeasurable measurable_id.aestronglyMeasurable,
      integral_map (likelihood_lip hn ε l).continuous.aemeasurable
        measurable_id.aestronglyMeasurable] at hu
    exact hu.trans (likelihood_mass hn ε l)
  obtain ⟨T,ht,htl,hpush⟩ := contract r (hconc (log_likelihood_concave ε l)) hr' hi hm'
  exact ⟨⟨r,hm,hr',hexp,T,ht,htl,hpush⟩⟩

namespace Profile

variable (p : Profile ε l)

def w (x : ℝ) := exp (p.r x)

theorem pos (x : ℝ) : 0 < p.w x := exp_pos _

theorem increasing : Monotone p.w := fun _ _ h => exp_le_exp.mpr (p.mono h)

theorem continuous : Continuous p.w := p.cont.rexp

theorem integral_law (hn : 0 < n) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (p.w x) ∂seedLaw) = ∫ y, f (likelihood ε l y) ∂stdGaussian (E (2*n)) := by
  rw [← integral_map p.continuous.aemeasurable hf.aestronglyMeasurable,
    show seedLaw.map p.w = _ from p.law,
    integral_map (likelihood_lip hn ε l).continuous.aemeasurable hf.aestronglyMeasurable]

theorem mass (hn : 0 < n) : (∫ x, p.w x ∂seedLaw) = 1 :=
  (p.integral_law hn measurable_id).trans (likelihood_mass hn ε l)

theorem bounded (hn : 0 < n) (x : ℝ) : p.w x ≤ count n := by
  by_contra! h
  have hs : (stdGaussian (E (2*n))).map (likelihood ε l) (Ioi (count n)) = 0 := by
    rw [Measure.map_apply (likelihood_lip hn ε l).continuous.measurable measurableSet_Ioi]
    have he : likelihood ε l ⁻¹' Ioi (count n) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => (likelihood_le _ _ _).not_gt hy
    rw [he,measure_empty]
  rw [← show seedLaw.map p.w = _ from p.law,
    Measure.map_apply p.continuous.measurable measurableSet_Ioi] at hs
  have hz : seedLaw (Ioi x) = 0 := measure_mono_null
    (fun z hz => show count n < p.w z from h.trans_le (p.increasing (le_of_lt hz))) hs
  exact (tail_pos x).ne' (by simp [tail,measureReal_def,hz])

theorem integrable_product (hn : 0 < n) {g : ℝ → ℝ} (hg : Integrable g seedLaw) :
    Integrable (fun x => p.w x * g x) seedLaw := by
  refine (hg.norm.const_mul (count n)).mono'
    (p.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (p.pos _)]
  exact mul_le_mul_of_nonneg_right (p.bounded hn _) (norm_nonneg _)

theorem transfer {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (p.T x) ∂seedLaw) = ∫ x, p.w x * g x ∂seedLaw := by
  rw [← integral_map p.lip.continuous.aemeasurable hg.aestronglyMeasurable,p.push,
    integral_withDensity_eq_integral_toReal_smul p.cont.rexp.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp [w,ENNReal.toReal_ofReal (exp_pos _).le]

end Profile

end GaussianTilts.Paper.Balanced
