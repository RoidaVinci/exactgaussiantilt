module

public import GaussianTilts.ProxModel
public import GaussianTilts.PilotPosterior
public import GaussianTilts.Additional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

open Balanced.Wrapper

variable {d : ℕ} {G b : ℝ} {V f : E d → ℝ} {P : Sampler d}

def One (P : Sampler d) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ f, IsInput 1 f → (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧
    seedLaw.map (P.out f) = tilt f ∧ P.cost 1 f ≤ ENNReal.ofReal b

theorem exact_eq {ν : Measure (E d)} [IsProbabilityMeasure ν] (h : IsInput 1 f)
    (he : Exact f ν) : ν = tilt f := by
  have : IsProbabilityMeasure (tilt f) := h.probability
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (he s hs).trans (tilted_real_apply h.integrable_exp s).symm

theorem unit_sampler (ha : Explicit) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 164 ∧ ∀ d : ℕ, 0 < d → ∃ P : Sampler d, One P b := by
  obtain ⟨_,b,C,hb,hb',_,h⟩ := ha
  refine ⟨b,hb,hb',fun d hd => ?_⟩
  obtain ⟨A,hA⟩ := h d hd
  refine ⟨(scalarAlgorithm A).policy,hb,fun f hf => ?_⟩
  obtain ⟨y,N,hy,hN,ht,hE,hc,_⟩ := hA f ((lip_iff zero_le_one).mpr hf)
  have : IsProbabilityMeasure (A.μ.map y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hs : (scalarAlgorithm A).Solves f 1 (ENNReal.ofReal b) (fun ν => ν = tilt f) :=
    ⟨y,N,hy,hN,ht.mono (fun _ he => he.2),exact_eq (ν := A.μ.map y) hf hE,by
      change work A.μ N 1 ≤ ENNReal.ofReal b
      simpa [work] using hc⟩
  exact hs.simulate zero_lt_one

def atPoint (G : ℝ) (z : (E d × ℝ) × E d) := shift G z.1.1 z.2

@[fun_prop] theorem atPoint_m (G : ℝ) : Measurable (atPoint (d := d) G) := by
  unfold atPoint shift
  fun_prop

def negAnswer (z : ((E d × ℝ) × E d) × ℝ) := -z.2

@[fun_prop] theorem negAnswer_m : Measurable (negAnswer (d := d)) := measurable_snd.neg

def conditionalProgram (P : Sampler d) (G : ℝ) : Randomized d (E d) (E d) :=
  ((P.asProgram.pre Prod.snd measurable_snd).translate (atPoint G) negAnswer
    (atPoint_m G) negAnswer_m).map (atPoint G) (atPoint_m G)

def oracle (G : ℝ) (V : E d → ℝ) (z : E d × ℝ) := weight G V z.1

theorem oracle_m (G : ℝ) (h : Measurable V) :
    Measurable (Function.uncurry (oracle G V)) := by
  unfold Function.uncurry oracle weight shift
  fun_prop

def conditionalExec (hG : 0 < G) (h : Lip G V) (hP : One P b) :
    Execution (conditionalProgram P G) V 1 b where
  out z := shift G z.1 (P.out (oracle G V z) z.2)
  cost z := P.count (oracle G V z) z.2
  ready := {z | P.Terminates (oracle G V z) z.2}
  out_m := (atPoint_m G).comp (measurable_id.prodMk
    (Parameters.out P (oracle_m G (potential_m hG h)) measurable_snd))
  cost_m := Parameters.count P (oracle_m G (potential_m hG h)) measurable_snd
  ready_m := Parameters.terminates P (oracle_m G (potential_m hG h)) measurable_snd
  ae_ready x := (hP.2 _ (unit hG h x)).1
  runs z hz := by
    have hu : P.asProgram.Runs (oracle G V z) z.2
        (P.out (oracle G V z) z.2) (P.count (oracle G V z) z.2) :=
      Policy.runs_asProgram hz
    have hv := Program.Runs.pre (w := z) measurable_snd hu
    have hw := hv.translate (f := V) (atPoint_m G) negAnswer_m (fun _ => rfl)
    exact hw.map (atPoint_m G)
  bound x := by
    have ho := unit hG h x
    exact (Allocation.queryCost_eq seedLaw (P.count_measurable ho.measurable)
      zero_lt_one).trans_le (hP.2 _ ho).2.2
  nonneg := hP.1

theorem conditional_mean (hG : 0 < G) (h : Lip G V) (hP : One P b)
    (y : E d) {v : E d → ℝ} (hv : BM v) :
    (∫ t, v ((conditionalExec hG h hP).value y t) ∂seedLaw) = cond G V v y := by
  have hw := unit hG h y
  rw [cond, ← (hP.2 _ hw).2.1, integral_map (P.out_measurable hw.measurable).aemeasurable
    (hv.comp (shift_m G y)).meas.aestronglyMeasurable]
  rfl

end GaussianTilts.Paper.Prox
