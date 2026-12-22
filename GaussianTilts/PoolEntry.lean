module

public import GaussianTilts.PoolRouteLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Start
open Leave (Ordinary ordinaryLaw width width_pos)

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

abbrev Tape (d : ℕ) (F R : Type) := Ordinary d F ⊕ R

def law (d : ℕ) (p : Plan) (μ : Measure F) (ν : Measure R) : Measure (Tape d F R) :=
  ENNReal.ofReal (width p/17) • (ordinaryLaw d μ).map Sum.inl +
    ENNReal.ofReal p.total • ν.map Sum.inr

def mass (p : Plan) := width p/17+p.total

theorem mass_pos (hp : p.Valid) : 0 < mass p :=
  add_pos (div_pos (width_pos hp) (by norm_num)) hp.total_pos

section Measures

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem law_mass (d : ℕ) (hp : p.Valid) (μ : Measure F) (ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    law d p μ ν univ = ENNReal.ofReal (mass p) := by
  rw [law,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ,preimage_univ,preimage_univ,
    measure_univ,measure_univ,mul_one,mul_one,mass,ENNReal.ofReal_add
      (div_pos (width_pos hp) (by norm_num)).le hp.total_pos.le]

instance finite (d : ℕ) (p : Plan) (μ : Measure F) (ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsFiniteMeasure (law d p μ ν) := by
  constructor
  rw [law,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ,preimage_univ,preimage_univ,
    measure_univ,measure_univ,mul_one,mul_one]
  finiteness

end Measures

theorem integral_law (p : Plan) (μ : Measure F) (ν : Measure R)
    {g : Tape d F R → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t, g t ∂law d p μ ν) =
      ENNReal.ofReal (width p/17)*(∫⁻ t, g (.inl t) ∂ordinaryLaw d μ) +
        ENNReal.ofReal p.total*(∫⁻ t, g (.inr t) ∂ν) := by
  rw [law,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    smul_eq_mul,smul_eq_mul,lintegral_map hg measurable_inl,lintegral_map hg measurable_inr]

def fromReverse : Report d → Signal d :=
  Sum.elim (fun _ => .inl ()) (fun m => .inr (.inr m))

theorem fromReverse_m (d : ℕ) : Measurable (fromReverse (d:=d)) :=
  measurable_const.sumElim (measurable_inr.comp measurable_inr)

def beginTrial (hp : p.Valid) (D : Routines d F R) : Program (Query d) (Tape d F R) (Signal d) :=
  (Leave.ordinary hp D).either (D.reverse.post _ (fromReverse_m d))

def output (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) : Tape d F R → Signal d :=
  Sum.elim (Leave.output hp M f) (fromReverse ∘ M.hit)

def probes (d : ℕ) (F R : Type) : Tape d F R → ℕ := Sum.elim (fun _ => 17) (fun _ => 0)

def mark (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) : Tape d F R → ℕ :=
  Sum.elim (Leave.extra hp M f) M.r

def cost (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) (t : Tape d F R) :=
  probes d F R t + mark hp M f t

theorem output_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    Measurable (output hp M f) :=
  (Leave.output_m hp M hf).sumElim ((fromReverse_m d).comp M.measurableHit)

theorem probes_m (d : ℕ) : Measurable (probes d F R) :=
  measurable_const.sumElim measurable_const

theorem mark_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    Measurable (mark hp M f) :=
  (Leave.extra_m hp M hf).sumElim M.measurableR

theorem cost_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    Measurable (cost hp M f) :=
  (probes_m d).add (mark_m hp M hf)

theorem runs (hp : p.Valid) (h : Implements D f M μ ν) (t : Tape d F R) :
    (beginTrial hp D).RunsLE (f ∘ point) t (output hp M f t) (cost hp M f t) := by
  cases t with
  | inl u => exact Leave.ordinary_run hp h u
  | inr r =>
    change (D.reverse.post _ (fromReverse_m d)).RunsLE _ r
      (fromReverse (M.hit r)) (0+M.r r)
    rw [zero_add]
    exact (h.reverse r).post _

end Start

end GaussianTilts.Paper.Balanced.Wrapper
