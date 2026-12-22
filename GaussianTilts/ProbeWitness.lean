module

public import GaussianTilts.ProbeWitnessRestart

@[expose] public section

/-! Gaussian blocks in the paid decision tree of Theorem 2. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc Allocation.Restart

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace First

variable {d : ℕ} {p : Plan}

theorem starts_m (A : Algorithm (Query d) (E d)) (i : ℕ) : MeasurableSet (startsAt A i) := by
  have h : Measurable (probeTag (d := d)) :=
    (measurable_const.sumElim ((measurable_of_countable some).comp measurable_fst)).sumElim
      measurable_const
  exact (h.comp ((A.valid 0).comp (measurable_id.prodMk measurable_const)))
    (measurableSet_singleton (some i))

variable [IsProbabilityMeasure (forwardLaw d)] [IsProbabilityMeasure (reverseLaw d)]

/-- Transfer the level-restricted law to any tape decoding with the specified
query prefix. The event in the conclusion is defined by the tree's first action. -/
theorem of_decode (hp : p.Valid) (hd : 0 < d) (A : Algorithm (Query d) (E d))
    (D : A.Ω → ℕ → Trial p d) (hD : MeasurePreserving D A.μ (stream (attempt hp d)))
    (tag : ∀ᵐ t ∂A.μ, probeTag (A.action 0 (t,fun _ => 0)) = level (first (D t)))
    (calls : ∀ᵐ t ∂A.μ, ∀ i, level (first (D t)) = some i →
      ∀ (j : Fin (size fast i)) (h : Fin j.val → ℝ),
        A.action j.val (t,h) = .inl (request i j (block i (first (D t))))) :
    GaussianFirst A := by
  intro i
  let W := fun t => block i (first (D t))
  have hw : Measurable W := (block_m d i).comp ((first_m p d).comp hD.measurable)
  let c := (attempt hp d (live p d))⁻¹ * price p i
  have eq : (A.μ.restrict (startsAt A i)).map W = c • panelLaw d i := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    rw [lintegral_map hφ hw,← lintegral_indicator (starts_m A i),
      lintegral_smul_measure,smul_eq_mul]
    refine Eq.trans ?_ (first_integral hp hd i hφ)
    refine Eq.trans ?_ (hD.lintegral_comp ((observe_m i hφ).comp (first_m p d)))
    refine lintegral_congr_ae ?_
    filter_upwards [tag] with t ht
    simp only [indicator,startsAt,mem_ofPred_eq,ht,observeLevel,W]
  have hm : A.μ (startsAt A i) = c := by
    let := centre_probability hd i
    have e := congrArg (fun μ : Measure (Panel d i) => μ univ) eq
    simpa only [Measure.map_apply hw MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_apply,smul_eq_mul,
      measure_univ,mul_one] using e
  refine ⟨starts_m A i,hm.symm ▸ ENNReal.mul_pos (ENNReal.inv_pos.mpr (measure_ne_top _ _)).ne'
    (price_pos hp i).ne',centreLaw d i,W,centre_probability hd i,hw,?_,?_⟩
  · rw [hm]
    exact eq
  · filter_upwards [tag,calls] with t ht hc
    exact fun h => hc i (ht.symm.trans h)

abbrev samplerTree (hp : p.Valid) (d : ℕ) [IsProbabilityMeasure (forwardLaw d)]
    [IsProbabilityMeasure (reverseLaw d)] :=
  Compile.tree (Try.program hp (primitives d)).repeatTrials (stream (attempt hp d))

theorem gaussian (hp : p.Valid) (hd : 0 < d) : GaussianFirst (samplerTree hp d) := by
  let μ := stream (attempt hp d)
  have hs := (Program.decode_law μ).quasiMeasurePreserving.ae
    (stops_ae (attempt hp d) (live_m p d) (live_ne hp hd))
  apply of_decode hp hd _ (Program.decode μ) (Program.decode_law μ)
  · filter_upwards [hs] with t ht
    obtain ⟨a,ha,he⟩ := first_query hp _ ht (pad 0 fun _ => 0)
    exact (congrArg (fun x => probeTag (Sum.elim Sum.inl
      (fun v : ℕ × E d => Sum.inr v.2) x)) ha).trans he
  · filter_upwards [hs] with t ht
    intro i hi j h
    exact congrArg (Sum.elim Sum.inl (fun v : ℕ × E d => Sum.inr v.2))
      (first_block hp _ ht i hi j (pad j.val h))

end First

/-- The charged sampler uses a Gaussian first block at every possible level.
The numerical assumptions are exactly those of the unit-scale theorem. -/
theorem gaussian_probes (rearrange : Ehrhard) (comparison : Pinelis)
    (contract : Caffarelli) (ls : Gross) : GaussianProbeClaim := by
  let hp := Economy.valid
  refine ⟨scales.2,Try.restartFee Economy.plan fixedBudget,(Try.restartFee_pos hp _).le,?_⟩
  intro d hd
  let := forward_probability hd
  let := reverse_probability hd
  refine ⟨First.samplerTree hp d,First.gaussian hp hd,?_⟩
  intro f hl
  have hf := (lip_iff zero_le_one).mp hl
  have h := implemented hd rearrange comparison hl
  have hw := within rearrange contract ls hd hl (p := Economy.plan) rfl
  have he := Try.event_m hp (values hf.measurable) hf.measurable
  have hy := Try.out_m hp (values hf.measurable) hf.measurable
  have hc := Try.cost_m hp (values hf.measurable) hf.measurable
  exact Compile.paid (Program.runsLE_repeat_ae he (Try.success_ne hp h hf)
    (Filter.Eventually.of_forall (Try.runs hp h)))
    (report_measurable he hy) (count_measurable he hc) hf
    (Try.report_target hp h hf)
    ((Try.mean_bound hp h hf hw).trans (ENNReal.ofReal_mono Economy.cost_upper))
    (Try.square_bound hp h hf hw)

end GaussianTilts.Paper.Balanced.Wrapper
