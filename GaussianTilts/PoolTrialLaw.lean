module

public import GaussianTilts.PoolTrial

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Try

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

variable [IsProbabilityMeasure μ]

open Latency (flag flag_m)

def raw (d : ℕ) (hp : p.Valid) (μ : Measure F) (ν : Measure R) :=
  (Start.law d p μ ν).prod (hp.ticketLaw μ)

def law (d : ℕ) (hp : p.Valid) (μ : Measure F) (ν : Measure R) :=
  (ENNReal.ofReal (Start.mass p))⁻¹ • raw d hp μ ν

instance probability (d : ℕ) (hp : p.Valid) (μ : Measure F) (ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (law d hp μ ν) where
  measure_univ := by
    rw [law,smul_apply,smul_eq_mul,raw,← univ_prod_univ,Measure.prod_prod,Start.law_mass d hp,
      measure_univ,mul_one,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr
        (Start.mass_pos hp)).ne' ENNReal.ofReal_ne_top]

theorem ticket_test (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] (ψ : E d → ℝ≥0∞) (s : Signal d) :
    (∫⁻ t, flag (grant hp M (t,s) = true) * ψ (value s) ∂hp.ticketLaw μ) =
      Leave.read ψ (Play.offered hp M μ ψ) s := by
  rcases s with x|x|x
  · simp [grant,combine,Latency.flag,Leave.read]
  · simp [grant,combine,Latency.flag,value,Leave.read]
  · change (∫⁻ t, flag (Play.won hp M (t,x) = true) * ψ x.1.1 ∂hp.ticketLaw μ) =
      Play.passes hp M μ x * ψ x.1.1
    exact lintegral_mul_const _ ((Play.won_flag hp M).comp (measurable_id.prodMk measurable_const))

theorem raw_law (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f)
    {ψ : E d → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ t, flag (t ∈ event hp M f) * ψ (out hp M f t) ∂raw d hp μ ν) =
      Weights.mass f * ∫⁻ x, ψ x ∂target f := by
  have he : Measurable (fun t => flag (t ∈ event hp M f)) :=
    flag_m (event_m hp M hf.measurable)
  have hm : Measurable (fun t => flag (t ∈ event hp M f) * ψ (out hp M f t)) :=
    he.mul (hψ.comp (out_m hp M hf.measurable))
  rw [raw,lintegral_prod _ hm.aemeasurable,← Weights.total hf hψ,
    ← Play.accepted hp h hf.measurable ψ,
    ← Start.entry_law hp h hf.measurable hψ (Play.offered_m hp M μ hψ)]
  exact lintegral_congr fun t => ticket_test hp M μ ψ (Start.output hp M f t)

theorem mass_eq (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f) :
    raw d hp μ ν (event hp M f) = Weights.mass f := by
  have ha := raw_law hp h hf (ψ := fun _ => 1) measurable_const
  let := hf.probability
  simpa [Latency.flag_integral (P:=fun t => t ∈ event hp M f)
    (event_m hp M hf.measurable)] using ha

theorem success_bound (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f) :
    1 ≤ ENNReal.ofReal (Start.mass p) * law d hp μ ν (event hp M f) := by
  rw [law,smul_apply,smul_eq_mul,ENNReal.mul_inv_cancel_left
    (ENNReal.ofReal_pos.mpr (Start.mass_pos hp)).ne' ENNReal.ofReal_ne_top,mass_eq hp h hf]
  exact Weights.mass_ge hf

theorem conditional (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f) :
    ((law d hp μ ν).restrict (event hp M f)).map (out hp M f) =
      law d hp μ ν (event hp M f) • target f := by
  refine Measure.ext_of_lintegral _ fun ψ hψ => ?_
  rw [lintegral_map hψ (out_m hp M hf.measurable),
    ← lintegral_indicator (event_m hp M hf.measurable),
    lintegral_smul_measure,smul_eq_mul,law,lintegral_smul_measure,smul_eq_mul,
    smul_apply,smul_eq_mul,mass_eq hp h hf,mul_assoc,← raw_law hp h hf hψ]
  congr 1
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ event hp M f <;> simp [indicator,Latency.flag,ht]

end Try

end GaussianTilts.Paper.Balanced.Wrapper
