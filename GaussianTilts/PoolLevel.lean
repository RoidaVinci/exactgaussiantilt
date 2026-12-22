module

public import GaussianTilts.PoolInsert
public import GaussianTilts.LatencyAccept

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Plan
variable {p : Plan} {j : ℕ} {F X : Type} [MeasurableSpace F] [MeasurableSpace X]

abbrev Board (p : Plan) (j : ℕ) (F : Type) :=
  (F × (p.Slot j → F)) × (unitInterval × unitInterval)

abbrev uniforms := (volume : Measure unitInterval).prod (volume : Measure unitInterval)

abbrev levelLaw (p : Plan) (j : ℕ) (μ : Measure F) :=
  (μ.prod (p.law j μ)).prod uniforms

def pass (p : Plan) (j : ℕ) (T s : ℝ) (Y : F → ℝ) (u : p.Board j F) : Prop :=
  (u.2.1:ℝ) ≤ p.keep j T s (Y u.1.1)

def used (p : Plan) (j : ℕ) (T s : ℝ) (Y : F → ℝ) := {u | p.pass j T s Y u}

def one (j : ℕ) (c : ℕ) := if j=0 then 0 else c

def allCost (p : Plan) (j : ℕ) (c : F → ℕ) (t : p.Slot j → F) := ∑ i, c (t i)

/-- On a retained block we charge all n fresh slots, including the
duplicates at the positions of the mark and of the partner. -/
def work (p : Plan) (j : ℕ) (T s : ℝ) (Y : F → ℝ) (c : F → ℕ) (u : p.Board j F) :=
  one j (c u.1.1) +
    (p.used j T s Y).indicator (fun t => p.allCost j c t.1.2) u

def Valid.win (hp : p.Valid) (j : ℕ) (T s : ℝ) (Y : F → ℝ) (u : p.Board j F) : Prop :=
  p.pass j T s Y u ∧ (u.2.2:ℝ) ≤
    hp.finish T j (hp.fill j s (Y u.1.1) (p.sample j Y u.1.2))

theorem allCost_m {t : X → p.Slot j → F} {c : X → F → ℕ}
    (hc : Measurable (Function.uncurry c)) (ht : Measurable t) :
    Measurable (fun x => p.allCost j (c x) (t x)) :=
  Finset.measurable_sum _ (f:=fun i x => c x (t x i)) fun i _ =>
    hc.comp (measurable_id.prodMk ((measurable_pi_apply i).comp ht))

theorem sample_m' {t : X → p.Slot j → F} {Y : X → F → ℝ}
    (hy : Measurable (Function.uncurry Y)) (ht : Measurable t) :
    Measurable (fun x => p.sample j (Y x) (t x)) :=
  Measurable.of_eval fun i =>
    hy.comp (measurable_id.prodMk ((measurable_pi_apply i).comp ht))

variable {T s : X → ℝ} {Y : X → F → ℝ} {c : X → F → ℕ} {u : X → p.Board j F}

theorem pass_m (hT : Measurable T) (hs : Measurable s)
    (hy : Measurable (Function.uncurry Y)) (hu : Measurable u) :
    MeasurableSet {x | p.pass j (T x) (s x) (Y x) (u x)} :=
  measurableSet_le (measurable_subtypeVal.comp hu.snd.fst)
    (p.keep_m _ hT hs (hy.comp (measurable_id.prodMk hu.fst.fst)))

theorem Valid.win_m (hp : p.Valid) (hT : Measurable T) (hs : Measurable s)
    (hy : Measurable (Function.uncurry Y)) (hu : Measurable u) :
    MeasurableSet {x | hp.win j (T x) (s x) (Y x) (u x)} :=
  (pass_m hT hs hy hu).inter
    (measurableSet_le (measurable_subtypeVal.comp hu.snd.snd)
      (hp.finish_m hT (hp.fill_m hs (hy.comp (measurable_id.prodMk hu.fst.fst))
        (sample_m' hy hu.fst.snd))))

theorem work_m (hT : Measurable T) (hs : Measurable s)
    (hy : Measurable (Function.uncurry Y)) (hc : Measurable (Function.uncurry c))
    (hu : Measurable u) :
    Measurable (fun x => p.work j (T x) (s x) (Y x) (c x) (u x)) := by
  have h := (measurable_of_countable (one j)).comp
    (hc.comp (measurable_id.prodMk hu.fst.fst))
  have he (x : X) :
      p.work j (T x) (s x) (Y x) (c x) (u x) =
        one j (c x (u x).1.1) +
        {x | p.pass j (T x) (s x) (Y x) (u x)}.indicator
          (fun y => p.allCost j (c y) (u y).1.2) x := by
    by_cases ha : p.pass j (T x) (s x) (Y x) (u x) <;> simp [work,used,indicator,ha]
  simp_rw [he]
  exact h.add ((allCost_m hc hu.fst.snd).indicator (pass_m hT hs hy hu))

end Plan

end GaussianTilts.Paper.Balanced.Wrapper
