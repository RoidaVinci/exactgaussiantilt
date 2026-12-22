module

public import GaussianTilts.GridMixture
public import GaussianTilts.PilotParameters
public import GaussianTilts.LocalCosts

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Grid

/-! Integer-indexed adaptive queries. One independent uniform shift in
each coordinate is drawn at the beginning and reused for all probes.
The reply table is an arbitrary function on the countable product grid. -/

open Allocation Pilot
variable {d : ℕ} {Y : Type*} [MeasurableSpace Y]
  {f : Space d → ℝ} {a η ε B L c D r : ℝ}
  {P : Sampler d} {ρ : Space d → Y} {reply : (Fin d → ℤ) → ℝ}

abbrev Shift (d : ℕ) := Fin d → unitInterval
abbrev Tape (d : ℕ) := Shift d × ℝ
abbrev shifts (d : ℕ) := Measure.pi (fun _ : Fin d => (volume : Measure unitInterval))
abbrev law (d : ℕ) := (shifts d).prod seedLaw

def index (a : ℝ) (t : Tape d × Space d) :=
  gridIndex a (fun i => (t.1.1 i).val) t.2

theorem index_measurable (d : ℕ) (a : ℝ) : Measurable (index (d := d) a) := by
  refine Measurable.of_eval fun i => ?_
  exact Int.measurable_floor.comp
    ((((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp
      measurable_snd).div_const a).add
        (((measurable_pi_apply i).comp measurable_fst.fst).subtypeVal))

def oracle (a : ℝ) (reply : (Fin d → ℤ) → ℝ) (u : Shift d) :=
  reply ∘ gridIndex a (fun i => (u i).val)

theorem oracle_measurable (a : ℝ) (reply : (Fin d → ℤ) → ℝ) :
    Measurable (Function.uncurry (fun t : Tape d => oracle a reply t.1)) :=
  (measurable_of_countable reply).comp (index_measurable d a)

def algorithm (P : Sampler d) (a : ℝ) (ρ : Space d → Y) (hρ : Measurable ρ) :
    Program (Fin d → ℤ) (Tape d) Y :=
  (((P.asProgram.pre Prod.snd measurable_snd).translate (index a) Prod.snd
    (index_measurable d a) measurable_snd).post ρ hρ)

def value (P : Sampler d) (a : ℝ) (reply : (Fin d → ℤ) → ℝ)
    (ρ : Space d → Y) (t : Tape d) := ρ (P.out (oracle a reply t.1) t.2)

def work (P : Sampler d) (a : ℝ) (reply : (Fin d → ℤ) → ℝ)
    (t : Tape d) := P.count (oracle a reply t.1) t.2

theorem value_measurable (P : Sampler d) (a : ℝ) (reply : (Fin d → ℤ) → ℝ)
    (hρ : Measurable ρ) : Measurable (value P a reply ρ) :=
  hρ.comp (Parameters.out P (oracle_measurable a reply) measurable_snd)

theorem work_measurable (P : Sampler d) (a : ℝ) (reply : (Fin d → ℤ) → ℝ) :
    Measurable (work P a reply) :=
  Parameters.count P (oracle_measurable a reply) measurable_snd

theorem runs (hρ : Measurable ρ) (t : Tape d)
    (h : P.Terminates (oracle a reply t.1) t.2) :
    (algorithm P a ρ hρ).Runs reply t (value P a reply ρ t) (work P a reply t) := by
  have h₁ := Program.Runs.pre (w := t) measurable_snd (Policy.runs_asProgram h)
  exact (h₁.translate (f := reply) (index_measurable d a) measurable_snd
    (fun _ => rfl)).post hρ

theorem executes (hρ : Measurable ρ)
    (ht : ∀ u, ∀ᵐ z ∂seedLaw, P.Terminates (oracle a reply u) z) :
    ∀ᵐ t ∂law d, (algorithm P a ρ hρ).Runs reply t (value P a reply ρ t) (work P a reply t) := by
  have h : ∀ᵐ t ∂law d, P.Terminates (oracle a reply t.1) t.2 :=
    (Measure.ae_prod_iff_ae_ae
      (Parameters.terminates P (oracle_measurable a reply) measurable_snd)).mpr
        (Eventually.of_forall ht)
  exact h.mono fun t h => runs hρ t h

theorem query_bound (hr : 0 < r)
    (hc : ∀ u, P.cost r (oracle a reply u) ≤ ENNReal.ofReal D) :
    queryCost (law d) (work P a reply) r ≤ ENNReal.ofReal D :=
  Local.product_cost (work_measurable P a reply) hr fun u =>
    (queryCost_eq seedLaw (c := fun v => work P a reply (u,v))
      ((work_measurable P a reply).comp (measurable_const.prodMk measurable_id)) hr).trans_le (hc u)

theorem output_bound (hρ : Measurable ρ)
    (hv : ∀ u, TVLe (seedLaw.map (ρ ∘ P.out (oracle a reply u))) ((target f).map ρ) ε) :
    TVLe ((law d).map (value P a reply ρ)) ((target f).map ρ) ε :=
  mixed_tv (value_measurable P a reply hρ) hv

end GaussianTilts.Grid
