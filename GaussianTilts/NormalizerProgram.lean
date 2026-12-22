module

public import GaussianTilts.NormalizerRecord
public import GaussianTilts.RecordPair

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! Realization of the array by finite collections of scalar-query programs.
Each pilot for ±β f is a translated call to the original scalar oracle. -/

open Program Allocation
variable {d : ℕ} {U : Sampler d} {f : Space d → ℝ} {B D ξ r : ℝ}

def armProgram (U : Sampler d) (B : ℝ) (k : ℕ) (a : Arm) :
    Program (Space d) ℝ ℝ :=
  (pilot U B k a).asProgram.translate (fun z => z.2)
    (fun t => factor B k a * t.2) measurable_snd (measurable_const.mul measurable_snd)

def entryProgram (U : Sampler d) (B : ℝ) (k : ℕ) : Program (Space d) Seeds unitInterval :=
  (collect (fun a => (armProgram U B k a).pre (fun u => u a) (measurable_pi_apply a))).post
    combine combine_measurable

def tableProgram (U : Sampler d) (B : ℝ) : Program (Space d) (ForwardTape B) (Table B) :=
  collect fun i => (entryProgram U B (index i)).pre (fun u => u i) (measurable_pi_apply i)

def pairProgram (U : Sampler d) (B : ℝ) (i : Cell B) : Program (Space d) PairSeeds Pair :=
  let p := entryProgram U B (index i)
  ((p.pre (fun v => v.1.1) measurable_fst.fst).pair
    (p.pre (fun v => v.1.2) measurable_fst.snd)).map
      (fun q => orient i q.2 q.1.2)
      (Allocation.measurable_curry_comp (orient_measurable i) measurable_snd measurable_fst.snd)

def arrangedProgram (U : Sampler d) (B : ℝ) : Program (Space d) (ReverseTape B) (Pairs B) :=
  collect fun i => (pairProgram U B i).pre (fun v => v i) (measurable_pi_apply i)

def routines (U : Sampler d) (B : ℝ) :
    ScoreRoutines (Space d) (Table B) (ForwardTape B) (ReverseTape B) where
  forward := ((tableProgram U B).pre Prod.snd measurable_snd).map
    (fun t => score t.1.1 t.2)
    (Allocation.measurable_curry_comp (score_measurable B) measurable_fst.fst measurable_snd)
  reverse := (arrangedProgram U B).post (fun p => .inr (reveal p))
    (measurable_inr.comp (reveal_measurable B))

namespace Assumptions

theorem arm_runs (h : Assumptions U B ξ r D f) (k : ℕ) (a : Arm) :
    ∀ᵐ t ∂seedLaw, (armProgram U B k a).Runs f t
      (estimate U B f k a t) (charge U B f k a t) := by
  filter_upwards [(h.pilot_spec k a).1] with t ht
  exact (Policy.runs_asProgram ht).translate measurable_snd
    (measurable_const.mul measurable_snd) (fun _ => rfl)

theorem entry_runs (h : Assumptions U B ξ r D f) (k : ℕ) :
    ∀ᵐ u ∂seedsLaw, (entryProgram U B k).Runs f u
      (entry U B f k u) (entryWork U B f k u) := by
  have he : ∀ᵐ u ∂seedsLaw, ∀ a, (armProgram U B k a).Runs f (u a)
      (estimate U B f k a (u a)) (charge U B f k a (u a)) :=
    ae_all_iff.mpr fun a => (measurePreserving_eval (fun _ : Arm => seedLaw) a).quasiMeasurePreserving.ae
      (h.arm_runs k a)
  filter_upwards [he] with u hu
  have hi (a : Arm) := Runs.pre (w := u) (measurable_pi_apply a) (hu a)
  exact (runs_collect hi).post combine_measurable

theorem table_runs (h : Assumptions U B ξ r D f) :
    ∀ᵐ u ∂forwardLaw B, (tableProgram U B).Runs f u (table U B f u) (fwdWork U B f u) := by
  have he : ∀ᵐ u ∂forwardLaw B, ∀ i, (entryProgram U B (index i)).Runs f (u i)
      (entry U B f (index i) (u i)) (entryWork U B f (index i) (u i)) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Cell B => seedsLaw) i).quasiMeasurePreserving.ae
      (h.entry_runs (index i))
  filter_upwards [he] with u hu
  exact runs_collect (fun i => Runs.pre (w := u) (measurable_pi_apply i) (hu i))

theorem pair_runs (h : Assumptions U B ξ r D f) (i : Cell B) :
    ∀ᵐ t ∂pairLaw, (pairProgram U B i).Runs f t
      (oriented i (entry U B f (index i)) t) (pairWork U B f (index i) t) := by
  have h1 : MeasurePreserving (fun t => t.1.1) pairLaw seedsLaw :=
    measurePreserving_fst.comp measurePreserving_fst
  have h2 : MeasurePreserving (fun t => t.1.2) pairLaw seedsLaw :=
    measurePreserving_snd.comp measurePreserving_fst
  filter_upwards [h1.quasiMeasurePreserving.ae (h.entry_runs (index i)),
    h2.quasiMeasurePreserving.ae (h.entry_runs (index i))] with t ht hu
  have hp := (Runs.pre (w := t) measurable_fst.fst ht).pair
    (Runs.pre (w := t) measurable_fst.snd hu)
  exact hp.map (Allocation.measurable_curry_comp (orient_measurable i)
    measurable_snd measurable_fst.snd)

theorem arranged_runs (h : Assumptions U B ξ r D f) :
    ∀ᵐ v ∂reverseLaw B, (arrangedProgram U B).Runs f v
      (arranged U B f v) (revWork U B f v) := by
  have he : ∀ᵐ v ∂reverseLaw B, ∀ i, (pairProgram U B i).Runs f (v i)
      (oriented i (entry U B f (index i)) (v i)) (pairWork U B f (index i) (v i)) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Cell B => pairLaw) i).quasiMeasurePreserving.ae
      (h.pair_runs i)
  filter_upwards [he] with v hv
  exact runs_collect (fun i => Runs.pre (w := v) (measurable_pi_apply i) (hv i))

theorem exec (h : Assumptions U B ξ r D f) (ℓ : ℝ) :
    (routines U B).Exec f (ops U B h.observed.1 ℓ)
      (baseLaw U B f) (forwardLaw B) (reverseLaw B) := by
  constructor
  · refine Eventually.of_forall fun a => ?_
    filter_upwards [h.table_runs] with u hu
    exact ((Runs.pre (w := (a,u)) measurable_snd hu).map
      (Allocation.measurable_curry_comp (score_measurable B)
        measurable_fst.fst measurable_snd)).le
  · filter_upwards [h.arranged_runs] with v hv
    rw [Operations.result,ite_eq_left (show v ∈ (ops U B h.observed.1 ℓ).ok from Set.mem_univ _)]
    exact (hv.post (measurable_inr.comp (reveal_measurable B))).le

end Assumptions

end GaussianTilts.Normalizer
