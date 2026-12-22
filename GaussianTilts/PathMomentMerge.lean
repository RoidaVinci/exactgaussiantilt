module

public import GaussianTilts.PathMomentRatio
public import GaussianTilts.FinalRecord

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! Independent products of records and the oriented normalizer array. -/

open Allocation

variable {Z W F G R T : Type} [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace R] [MeasurableSpace T]
  {P : Measure Z} {μ : Measure F} {Q : Measure W} {ν : Measure G}
  {S : Z → F → ℝ} {l : Z → ℝ} {a b : ℝ}

variable {M : Operations Z F R} {N : Operations W G T} {j : W → ℝ} {k : ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]

theorem Moment.merge (h : Moment P μ M.S l a) (h' : Moment Q ν N.S j b)
    (hl : Measurable l) (hj : Measurable j)
    (hk : 1 ≤ Real.exp k) {t : Z × W → ℝ} (ht : ∀ z, 0 < t z) (hm : Measurable t) :
    Moment (P.prod Q) (μ.prod ν) (M.merge N (Real.exp k) hk t ht hm).S
      (fun z => l z.1 + j z.2) (2*k+(a+b)) := by
  have h₁ := h.seq (Q := Q) (ν := ν) (V := fun _ => N.S) (j := fun _ => j)
    (fun _ => h') M.measurableS hl (N.measurableS.comp measurable_snd) (hj.comp measurable_snd)
  exact h₁.scale
    ((M.measurableS.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (N.measurableS.comp (measurable_fst.snd.prodMk measurable_snd.snd)))
    ((hl.comp measurable_fst).add (hj.comp measurable_snd)) k

variable {d : ℕ} {f : Space d → ℝ}

theorem array (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Moment (Normalizer.baseLaw U B f) (Normalizer.forwardLaw B)
      (Normalizer.ops U B hf 7).S (fun _ => 0) 2 := by
  simpa only [Moment,square,neg_zero,Real.exp_zero,one_mul] using
    Normalizer.ops_second_lintegral U B hf 7

theorem Moment.attach (h : Moment P μ M.S l a) (hl : Measurable l)
    (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Moment (P.prod (Normalizer.baseLaw U B f)) (μ.prod (Normalizer.forwardLaw B))
      (FinalSampler.combined M U B hf).S (fun z => l z.1) (a+2) := by
  have := Normalizer.baseLaw_probability U B hf
  let J := Normalizer.ops U B hf 7
  have h₁ := h.seq (Q := Normalizer.baseLaw U B f) (ν := Normalizer.forwardLaw B)
    (V := fun _ => J.S) (j := fun _ _ => 0)
    (fun _ => array U B hf) M.measurableS hl
    (J.measurableS.comp measurable_snd) measurable_const
  simpa only [FinalSampler.combined,Operations.merge,one_mul,add_zero,J] using h₁

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem tilted_prod [SFinite Q] (P : Measure Z) (hl : Measurable l) (hj : Measurable j) :
    (tiltedLaw P l).prod (tiltedLaw Q j) =
      tiltedLaw (P.prod Q) (fun z => l z.1 + j z.2) := by
  rw [tiltedLaw,tiltedLaw,tiltedLaw,prod_withDensity (tiltWeight_meas hl) (tiltWeight_meas hj)]
  congr 1
  funext z
  rw [tiltWeight,tiltWeight,tiltWeight,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem tilted_left (P : Measure Z) (Q : Measure W) [SFinite Q] (hl : Measurable l) :
    (tiltedLaw P l).prod Q = tiltedLaw (P.prod Q) (fun z => l z.1) :=
  prod_withDensity_left (tiltWeight_meas hl)

end GaussianTilts.PathMoment
