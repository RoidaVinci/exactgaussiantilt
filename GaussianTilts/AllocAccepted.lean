module

public import GaussianTilts.AllocModel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

theorem measurable_curry_comp {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {f : B → C → D} (hf : Measurable (Function.uncurry f))
    {g : A → B} {h : A → C} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun a => f (g a) (h a) :=
  hf.comp (hg.prodMk hh)

theorem measurable_curry_fixed {B C D : Type*} [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {f : B → C → D} (hf : Measurable (Function.uncurry f))
    (b : B) : Measurable (f b) :=
  measurable_curry_comp hf (measurable_const (a := b)) measurable_id

theorem measurable_curry_left {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {f : B → C → D} (hf : Measurable (Function.uncurry f))
    {g : A → B} (hg : Measurable g) :
    Measurable (Function.uncurry (fun a c => f (g a) c)) :=
  measurable_curry_comp hf (hg.comp measurable_fst) measurable_snd

namespace Operations

variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  (M : Operations Z F R) {j k : ℕ}

/-- The normalized scores on a fresh forward block. -/
def block (j : ℕ) (z : Z) (u : Slot j → F) := values (M.ratio z) u

theorem block_valid (j : ℕ) (z : Z) (u : Slot j → F) : valid (M.block j z u) :=
  fun _ => M.ratioPos _ _

theorem block_measurable (j : ℕ) : Measurable (Function.uncurry (M.block j)) := by
  refine Measurable.of_eval fun i => ?_
  exact M.measurableRatio.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- This number uses only stored scores and one evaluation of T. It is the
result of integrating out two finite random choices in the sampler. -/
def pass (k j : ℕ) (p : Z × ℝ) (u : Slot j → F) :=
  unmark (acceptOrbit k) (M.block j p.1 u) (p.2 / M.T p.1)

theorem pass_measurable (k j : ℕ) : Measurable (Function.uncurry (M.pass k j)) :=
  measurable_unmark acceptOrbit_measurable
    ((M.block_measurable j).comp ((measurable_fst.fst).prodMk measurable_snd))
    ((measurable_fst.snd).div (M.measurableT.comp measurable_fst.fst))

theorem pass_mem (hk : 0 < k) {p : Z × ℝ} (hp : 0 < p.2) (u : Slot j → F) :
    M.pass k j p u ∈ Set.Icc (0:ℝ) 1 :=
  inserted_accept_mem hk (M.block_valid _ _ _) (div_pos hp (M.tPos _))

variable (μ : Measure F) [IsProbabilityMeasure μ]

def passMean (k j : ℕ) (p : Z × ℝ) :=
  ∫⁻ u, ENNReal.ofReal (M.pass k j p u) ∂iid μ j

theorem passMean_measurable (k j : ℕ) : Measurable (M.passMean μ k j) :=
  (M.pass_measurable k j).ennreal_ofReal.lintegral_prod_right'

theorem passMean_eq (hk : 0 < k) (j : ℕ) {p : Z × ℝ} (hp : 0 < p.2) :
    M.passMean μ k j p =
      ENNReal.ofReal (∫ u, M.pass k j p u ∂iid μ j) := by
  have hm : Measurable (M.pass k j p) :=
    measurable_curry_fixed (M.pass_measurable k j) p
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_unit hm (M.pass_mem hk hp))
    (Eventually.of_forall fun u => (M.pass_mem hk hp u).1)).symm

/-- Conditional density of accepted z at level j, obtained from the reverse
density with the pass probability as a test. -/
def levelMass (k j : ℕ) (z : Z) :=
  ∫⁻ t, M.density (z,t) * M.passMean μ k j (M.forwardPair (z,t)) ∂μ

theorem levelMass_measurable (k j : ℕ) : Measurable (M.levelMass μ k j) :=
  (M.measurableDensity.mul ((M.passMean_measurable μ k j).comp
    M.measurablePair)).lintegral_prod_right'

theorem levelMass_eq (hk : 0 < k) (j : ℕ) {z : Z} (hX : Good μ (M.ratio z)) :
    M.levelMass μ k j z =
      ENNReal.ofReal ((M.T z / M.K) * (incrementMean μ (M.ratio z) j / weight k j)) := by
  let q := fun (t : F) (u : Slot j → F) => M.pass k j (M.forwardPair (z,t)) u
  let Q := fun t => ∫ u, q t u ∂iid μ j
  have hm : Measurable (Function.uncurry q) :=
    measurable_curry_left (M.pass_measurable k j) (g := fun t => M.forwardPair (z,t))
      (M.measurablePair.comp ((measurable_const (a := z)).prodMk measurable_id))
  have hQm : Measurable Q := hm.stronglyMeasurable.integral_prod_right.measurable
  have hq (t : F) (u : Slot j → F) : q t u ∈ Set.Icc (0:ℝ) 1 :=
    M.pass_mem hk (p := M.forwardPair (z,t)) (M.sPos z t) _
  have hQb (t : F) : ‖Q t‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := iid μ j) (f := q t)
      (Eventually.of_forall fun u => (Real.norm_of_nonneg (hq t u).1).trans_le (hq t u).2)
    simpa [Q] using h
  have hi : Integrable (fun t => M.ratio z t * Q t) μ :=
    hX.integrable.mul_bdd hQm.aestronglyMeasurable (Eventually.of_forall hQb)
  have hp : 0 ≤ᵐ[μ] (fun t => M.ratio z t * Q t) :=
    Eventually.of_forall fun t => mul_nonneg (M.ratioPos _ _).le
      (integral_nonneg fun u => (hq t u).1)
  have hT := M.tPos z
  have hK := M.kPos
  have he : (∫ t, M.ratio z t * Q t ∂μ) = incrementMean μ (M.ratio z) j / weight k j :=
    level_identity hX hk j
  rw [← he, ENNReal.ofReal_mul (div_pos hT hK).le, ofReal_integral_eq_lintegral_ofReal hi hp,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [M.passMean_eq μ hk j (p := M.forwardPair (z,t)) (M.sPos _ _)]
  change ENNReal.ofReal (M.S z t / M.K) * ENNReal.ofReal (Q t) =
      ENNReal.ofReal (M.T z / M.K) * ENNReal.ofReal (M.ratio z t * Q t)
  rw [← ENNReal.ofReal_mul (div_pos (M.sPos _ _) hK).le,
    ← ENNReal.ofReal_mul (div_pos hT hK).le, ratio]
  congr 1
  field_simp

theorem summed_levelMass (hk : 0 < k) {z : Z} (hX : Good μ (M.ratio z)) :
    (∑' j, ENNReal.ofReal (levelProb k j) * M.levelMass μ k j z) =
      ENNReal.ofReal (M.T z / (M.K * W k)) := by
  have hs := increment_hasSum hX
  have hT := M.tPos z
  have hK := M.kPos
  have hW := W_pos hk
  have he (j : ℕ) : ENNReal.ofReal (levelProb k j) * M.levelMass μ k j z =
      ENNReal.ofReal (M.T z / (M.K * W k)) * ENNReal.ofReal (incrementMean μ (M.ratio z) j) := by
    rw [M.levelMass_eq μ hk j hX, ← ENNReal.ofReal_mul (levelProb_pos hk j).le,
      ← ENNReal.ofReal_mul (by positivity), levelProb]
    have hw := weight_pos hk j
    congr 1
    field_simp
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
    (incrementMean_nonneg _ _) hs.summable, hs.tsum_eq, ENNReal.ofReal_one, mul_one]

variable {M μ} {P : Measure Z} {ν : Measure R}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
theorem ReverseLaw.accepted_level (hR : M.ReverseLaw P μ ν) {f : Z → ℝ≥0∞}
    (hf : Measurable f) (k j : ℕ) :
    (∫⁻ w in M.ok, M.passMean μ k j (M.exposed w) * f (M.state w) ∂ν) =
      ∫⁻ z, M.levelMass μ k j z * f z ∂P := by
  have hm : Measurable (fun p : Z × ℝ => M.passMean μ k j p * f p.1) :=
    (M.passMean_measurable μ k j).mul (hf.comp measurable_fst)
  refine (hR.lintegral hm).trans ?_
  have hmeas : Measurable (fun p : Z × F =>
      M.density p * (M.passMean μ k j (M.forwardPair p) * f (M.forwardPair p).1)) :=
    M.measurableDensity.mul (hm.comp M.measurablePair)
  rw [lintegral_prod _ hmeas.aemeasurable]
  apply lintegral_congr
  intro z
  have hg : Measurable (fun t : F => M.density (z,t) * M.passMean μ k j (M.forwardPair (z,t))) :=
    (M.measurableDensity.mul
    ((M.passMean_measurable μ k j).comp M.measurablePair)).comp
    (measurable_const (a := z) |>.prodMk measurable_id)
  unfold levelMass
  rw [← lintegral_mul_const _ hg]
  exact lintegral_congr fun _ => (mul_assoc _ _ _).symm

theorem ReverseLaw.accepted_sum (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hk : 0 < k) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    (∑' j, ENNReal.ofReal (levelProb k j) *
      ∫⁻ w in M.ok, M.passMean μ k j (M.exposed w) * f (M.state w) ∂ν) =
      ∫⁻ z, ENNReal.ofReal (M.T z / (M.K * W k)) * f z ∂P := by
  simp_rw [hR.accepted_level hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm (j : ℕ) : AEMeasurable (fun z => ENNReal.ofReal (levelProb k j) *
      (M.levelMass μ k j z * f z)) P := (((M.levelMass_measurable μ k j).mul hf).const_mul
    (ENNReal.ofReal (levelProb k j))).aemeasurable (μ := P)
  rw [← lintegral_tsum hm]
  apply lintegral_congr_ae
  filter_upwards [hR.good hL] with z hz
  simp only [← mul_assoc, ENNReal.tsum_mul_right, M.summed_levelMass μ hk hz]
end Operations

end GaussianTilts.Allocation
