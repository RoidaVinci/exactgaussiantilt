module

public import GaussianTilts.PilotLink

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Independent finite repetition of a randomized program. The oracle is
shared and fixed, whereas each repetition gets an independent seed. -/
open Allocation

variable {d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {f : Space d → ℝ} {r C : ℝ} {p : Randomized d X Y}

def deck (n : ℕ) := Program.decode (seeds n)

theorem deck_law (n : ℕ) : MeasurePreserving (deck n) seedLaw (seeds n) :=
  Program.decode_law _

@[fun_prop] theorem deck_m (n : ℕ) : Measurable (deck n) := (deck_law n).measurable

theorem card_law {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun t => deck n t i) seedLaw seedLaw :=
  (measurePreserving_eval (fun _ => seedLaw) i).comp (deck_law n)

def independent (p : Randomized d X Y) (n : ℕ) : Randomized d X (Fin n → Y) :=
  Program.collectFin n fun i =>
    p.pre (fun z : X × ℝ => (z.1,deck n z.2 i)) (by fun_prop)

theorem independent_cost {c : ℝ → ℕ} (hc : Measurable c) (hr : 1 ≤ r)
    (h : queryCost seedLaw c r ≤ ENNReal.ofReal C) (n : ℕ) :
    queryCost seedLaw (fun t => ∑ i, c (deck n t i)) r ≤ ENNReal.ofReal ((n:ℝ)*C) := by
  let F : Fin n → ℝ → ℕ := fun i t => c (deck n t i)
  have hm (i : Fin n) : Measurable (F i) := hc.comp (card_law i).measurable
  have hsum := queryCost_sum seedLaw hm hr
  refine hsum.trans ((Finset.sum_le_sum (fun i _ =>
    (queryCost_comp (card_law i) hc r).trans_le h)).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  simp

namespace Execution

def independent (U : Execution p f r C) (hr : 1 ≤ r) (n : ℕ) :
    Execution (Pilot.independent p n) f r ((n:ℝ)*C) where
  out z i := U.value z.1 (deck n z.2 i)
  cost z := ∑ i, U.charge z.1 (deck n z.2 i)
  ready := {z | ∀ i, (z.1,deck n z.2 i) ∈ U.ready}
  out_m := Measurable.of_eval fun i => U.out_m.comp
    (measurable_fst.prodMk ((card_law i).measurable.comp measurable_snd))
  cost_m := by
    have := U.cost_m
    unfold charge
    fun_prop
  ready_m := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => U.ready_m.preimage
      (measurable_fst.prodMk ((card_law i).measurable.comp measurable_snd))
  ae_ready x := ae_all_iff.mpr fun i =>
    (card_law i).quasiMeasurePreserving.ae (U.ae_ready x)
  runs z hz := by
    unfold Pilot.independent
    refine Program.runs_collectFin (w := fun i => U.charge z.1 (deck n z.2 i)) ?_
    intro i
    exact U.runs _ (hz i)
  bound x := independent_cost (U.charge_m x) hr (U.bound x) n
  nonneg := mul_nonneg (Nat.cast_nonneg _) U.nonneg

@[simp] theorem independent_value (U : Execution p f r C) (hr : 1 ≤ r)
    (n : ℕ) (x : X) (t : ℝ) :
    (U.independent hr n).value x t = (fun i => U.value x (deck n t i)) := rfl

theorem independent_law (U : Execution p f r C) (hr : 1 ≤ r)
    (n : ℕ) (x : X) {s : Set (Fin n → Y)} (hs : MeasurableSet s) :
    seedLaw.real {t | (U.independent hr n).value x t ∈ s} =
      (seeds n).real {t | (fun i => U.value x (t i)) ∈ s} := by
  have hm : Measurable (fun t : Fin n → ℝ => fun i => U.value x (t i)) :=
    Measurable.of_eval fun i => (U.value_m x).comp (measurable_pi_apply _)
  exact (deck_law n).measureReal_preimage (hs.preimage hm).nullMeasurableSet

end Execution
end GaussianTilts.Pilot
