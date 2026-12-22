module

public import GaussianTilts.ProgramCompile
public import GaussianTilts.AllocWork
public import GaussianTilts.PilotMedian

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! A randomized adaptive program reads an ordinary parameter and one seed.
A certificate proves its response and cost jointly measurably, for a fixed
oracle, off a jointly measurable null exception in each section. This last
condition permits adaptive composition without unmeasurable exceptional sets. -/
open Allocation

abbrev Randomized (d : ℕ) (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] :=
  Program (Space d) (X × ℝ) Y

variable {d : ℕ} {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace W] {f : Space d → ℝ} {r C D : ℝ}
  {p : Randomized d X Y}

structure Execution (p : Randomized d X Y) (f : Space d → ℝ) (r C : ℝ) where
  out : X × ℝ → Y
  cost : X × ℝ → ℕ
  ready : Set (X × ℝ)
  out_m : Measurable out
  cost_m : Measurable cost
  ready_m : MeasurableSet ready
  ae_ready : ∀ x, ∀ᵐ t ∂seedLaw, (x,t) ∈ ready
  runs : ∀ z ∈ ready, p.Runs f z (out z) (cost z)
  bound : ∀ x, queryCost seedLaw (fun t => cost (x,t)) r ≤ ENNReal.ofReal C
  nonneg : 0 ≤ C

namespace Execution

def value (U : Execution p f r C) (x : X) (t : ℝ) := U.out (x,t)
def charge (U : Execution p f r C) (x : X) (t : ℝ) := U.cost (x,t)

@[fun_prop] theorem value_m (U : Execution p f r C) (x : X) : Measurable (U.value x) :=
  U.out_m.comp (measurable_const.prodMk measurable_id)

@[fun_prop] theorem charge_m (U : Execution p f r C) (x : X) : Measurable (U.charge x) :=
  U.cost_m.comp (measurable_const.prodMk measurable_id)

theorem ae_runs (U : Execution p f r C) (x : X) :
    ∀ᵐ t ∂seedLaw, p.Runs f (x,t) (U.value x t) (U.charge x t) :=
  (U.ae_ready x).mono fun _ ht => U.runs _ ht

def relax (U : Execution p f r C) (h : C ≤ D) : Execution p f r D :=
  { U with
    bound := fun x => (U.bound x).trans (ENNReal.ofReal_mono h)
    nonneg := U.nonneg.trans h }

@[simp] theorem relax_value (U : Execution p f r C) (h : C ≤ D) (x : X) (t : ℝ) :
    (U.relax h).value x t = U.value x t := rfl

def pure (f : Space d → ℝ) (hr : 1 ≤ r) {g : X × ℝ → Y} (hg : Measurable g) :
    Execution (Program.pure (Space d) g hg) f r 0 where
  out := g
  cost _ := 0
  ready := univ
  out_m := hg
  cost_m := measurable_const
  ready_m := MeasurableSet.univ
  ae_ready _ := Eventually.of_forall fun _ => mem_univ _
  runs z _ := Program.runs_pure _ f hg z
  bound _ := by rw [queryCost_const _ _ (zero_lt_one.trans_le hr)]; simp
  nonneg := le_rfl

def query (hf : Measurable f) (hr : 1 ≤ r) {g : X × ℝ → Space d} (hg : Measurable g) :
    Execution (Program.query g hg) f r 1 where
  out z := f (g z)
  cost _ := 1
  ready := univ
  out_m := hf.comp hg
  cost_m := measurable_const
  ready_m := MeasurableSet.univ
  ae_ready _ := Eventually.of_forall fun _ => mem_univ _
  runs z _ := Program.runs_query f hg z
  bound _ := by rw [queryCost_const _ _ (by linarith)]; simp
  nonneg := zero_le_one

def map (U : Execution p f r C) {g : (X × ℝ) × Y → Z} (hg : Measurable g) :
    Execution (p.map g hg) f r C where
  out z := g (z,U.out z)
  cost := U.cost
  ready := U.ready
  out_m := hg.comp (measurable_id.prodMk U.out_m)
  cost_m := U.cost_m
  ready_m := U.ready_m
  ae_ready := U.ae_ready
  runs z hz := (U.runs z hz).map hg
  bound := U.bound
  nonneg := U.nonneg

@[simp] theorem map_value (U : Execution p f r C) {g : (X × ℝ) × Y → Z}
    (hg : Measurable g) (x : X) (t : ℝ) :
    (U.map hg).value x t = g ((x,t),U.value x t) := rfl

def pre (U : Execution p f r C) {g : W → X} (hg : Measurable g) :
    Execution (p.pre (fun z : W × ℝ => (g z.1, z.2))
      ((hg.comp measurable_fst).prodMk measurable_snd)) f r C where
  out z := U.out (g z.1, z.2)
  cost z := U.cost (g z.1, z.2)
  ready := (fun z : W × ℝ => (g z.1, z.2)) ⁻¹' U.ready
  out_m := U.out_m.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  cost_m := U.cost_m.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  ready_m := U.ready_m.preimage ((hg.comp measurable_fst).prodMk measurable_snd)
  ae_ready x := U.ae_ready (g x)
  runs _ hz := U.runs _ hz
  bound x := U.bound (g x)
  nonneg := U.nonneg

@[simp] theorem pre_value (U : Execution p f r C) {g : W → X} (hg : Measurable g)
    (x : W) (t : ℝ) : (U.pre hg).value x t = U.value (g x) t := rfl

theorem policy [Nonempty Y] (U : Execution p f r C) (x : X) :
    let P := p.policy (fun t => (x,t)) (measurable_const.prodMk measurable_id)
    (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧ (P.out f =ᵐ[seedLaw] U.value x) ∧
      P.cost r f ≤ ENNReal.ofReal C := by
  let P := p.policy (fun t => (x,t)) (measurable_const.prodMk measurable_id)
  have h : ∀ᵐ t ∂seedLaw, P.Terminates f t ∧ P.out f t = U.value x t ∧
      P.count f t = U.charge x t :=
    (U.ae_runs x).mono fun t ht => ht.policy (measurable_const.prodMk measurable_id)
  refine ⟨h.mono fun _ ht => ht.1,h.mono fun _ ht => ht.2.1,?_⟩
  have hc : (fun t => (P.count f t : ℝ)) =ᵐ[seedLaw] fun t => (U.charge x t : ℝ) :=
    h.mono fun _ ht => congrArg Nat.cast ht.2.2
  change P.cost r f ≤ _
  rw [Policy.cost,eLpNorm_congr_ae hc]
  by_cases hr : 0 < r
  · rw [← queryCost_eq _ (U.charge_m x) hr]
    exact U.bound x
  have hm : Measurable (fun t => (U.charge x t : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (U.charge_m x)
  rw [ENNReal.ofReal_of_nonpos (not_lt.mp hr), eLpNorm_exponent_zero hm.aestronglyMeasurable]
  exact bot_le

end Execution
end GaussianTilts.Pilot
