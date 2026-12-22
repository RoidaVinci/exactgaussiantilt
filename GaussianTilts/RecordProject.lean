module

public import GaussianTilts.RecordMarginal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Allocation

/-! Query-preserving negation, a two-query target program, and the
last allocation followed by a measurable endpoint projection. -/

variable {d : ℕ} {Z : Type} {F R : Type*}
  [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R} {f : Space d → ℝ}
  {M : Operations Z F R}

def ScoreRoutines.negate (D : ScoreRoutines (Space d) Z F R) : ScoreRoutines (Space d) Z F R where
  forward := D.forward.translate Prod.snd (fun w => -w.2) measurable_snd measurable_snd.neg
  reverse := D.reverse.translate Prod.snd (fun w => -w.2) measurable_snd measurable_snd.neg

theorem ScoreRoutines.Exec.negate {D : ScoreRoutines (Space d) Z F R}
    (h : D.Exec (-f) M P μ ν) : D.negate.Exec f M P μ ν := by
  constructor
  · filter_upwards [h.forward] with z hz
    filter_upwards [hz] with t ht
    exact ht.translate measurable_snd measurable_snd.neg (fun _ => rfl)
  · filter_upwards [h.reverse] with t ht
    exact ht.translate measurable_snd measurable_snd.neg (fun _ => rfl)

def endpointProgram (e₁ e₂ : Z → Space d) (a : Z → ℝ)
    (h₁ : Measurable e₁) (h₂ : Measurable e₂) (ha : Measurable a) :
    Program (Space d) Z ℝ :=
  ((Program.query e₁ h₁).pair (Program.query e₂ h₂)).map
    (fun z => Real.exp (z.2.1 + -z.2.2 + a z.1))
    ((measurable_snd.fst.add measurable_snd.snd.neg).add (ha.comp measurable_fst)).exp

theorem endpointProgram_runs (f : Space d → ℝ)
    {e₁ e₂ : Z → Space d} {a : Z → ℝ}
    (h₁ : Measurable e₁) (h₂ : Measurable e₂) (ha : Measurable a) (z : Z) :
    (endpointProgram e₁ e₂ a h₁ h₂ ha).RunsLE f z
      (Real.exp (f (e₁ z) + (-f) (e₂ z) + a z)) 2 := by
  have h₁' := (Program.runs_query f h₁ z).le
  have h₂' := (Program.runs_query f h₂ z).le
  exact (h₁'.pair h₂').map
    ((measurable_snd.fst.add measurable_snd.snd.neg).add (ha.comp measurable_fst)).exp

namespace Routines
open scoped Program

variable [StandardBorelSpace F] [StandardBorelSpace R]
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {D : Routines (Space d) Z F R} {r K₀ z₀ U V : ℝ}

def projected (D : Routines (Space d) Z F R) (ν : Measure R) (μ : Measure F)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (r : ℝ)
    (e : Z → Space d) (he : Measurable e) : Sampler d := by
  have := runLaw_probability ν μ r
  exact ((D.sampler r).post e he).compile (runLaw ν μ r)

theorem Implements.projected (hD : D.Implements f M P μ ν) (hf : Measurable f)
    (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hr : 1 ≤ r) (hK : M.K ≤ K₀) (hz : 0 < z₀) (hZ : z₀ ≤ M.normalizer P)
    {e : Z → Space d} (he : Measurable e)
    (hE : (M.targetLaw P).map e = GaussianTilts.target f)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hu' : queryCost ν M.reverseWork r ≤ ENNReal.ofReal U)
    (hv' : M.weightedForward P μ r ≤ ENNReal.ofReal V) :
    (∀ᵐ t ∂seedLaw, (D.projected ν μ r e he).Terminates f t) ∧
    seedLaw.map ((D.projected ν μ r e he).out f) = GaussianTilts.target f ∧
    (D.projected ν μ r e he).cost r f ≤
      ENNReal.ofReal (costConstant r K₀ z₀ * (1 + U + V)) := by
  have := runLaw_probability ν μ r
  have hrun : ∀ᵐ t ∂runLaw ν μ r, ((D.sampler r).post e he).RunsLE f t
      ((e ∘ M.sample r) t) (M.queries r t) :=
    (hD.sampler_ae hf hR hL r).mono fun _ h => h.post he
  refine ⟨Program.compile_terminates hrun,?_,?_⟩
  · refine (Program.compile_law hrun (he.comp (M.sample_measurable r))).trans ?_
    rw [← Measure.map_map he (M.sample_measurable r), hR.exact hL r, hE]
  · refine (Program.compile_cost hrun (M.queries_measurable r) r hf).trans ?_
    rw [← queryCost_eq _ (M.queries_measurable r) (zero_lt_one.trans_le hr)]
    refine (hR.query_bound hL hr hK hz hZ).trans ?_
    rw [ENNReal.ofReal_mul (costConstant_pos hr (M.kPos.trans_le hK) hz).le,
      ENNReal.ofReal_add (by positivity) hv, ENNReal.ofReal_add zero_le_one hu, ENNReal.ofReal_one]
    exact mul_le_mul_right (add_le_add (add_le_add le_rfl hu') hv') _

end Routines
end GaussianTilts.Allocation
