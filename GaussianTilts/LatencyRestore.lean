module

public import GaussianTilts.LatencyAnd
public import GaussianTilts.LatencyChoice

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

/-! One full search, followed by an independent bounded correction
only on a failed label. -/

abbrev Report := ℕ × Bool
abbrev Scan (Q X : Type) [MeasurableSpace Q] [MeasurableSpace X] :=
  Program Q (X × ℝ) Report

structure Plan (X : Type) [MeasurableSpace X] where
  rule : X × ℝ → Report
  charge : X → ℕ → ℕ
  mr : Measurable rule
  mc : Measurable (Function.uncurry charge)

variable {Q X : Type} [MeasurableSpace Q] [MeasurableSpace X]
    {f : Q → ℝ} {x : X} {a : ℕ → Toss X} {P : ℕ → Job Q X} {S : Scan Q X} {Y : Plan X}

def continueWith (P : ℕ → Job Q X) (y : Report) : Program Q (Pair X × Report) Bool :=
  if y.2 then Program.pure Q (fun _ => false) measurable_const
  else (P y.1).pre (fun p => right p.1) (right_m.comp measurable_fst)

def after (P : ℕ → Job Q X) : Program Q (Pair X × Report) Bool :=
  Program.select Prod.snd measurable_snd (continueWith P)

def restore (S : Scan Q X) (P : ℕ → Job Q X) : Job Q X :=
  encodeCode seeds ((S.pre left left_m).bind (after P))

namespace Plan

def fresh (Y : Plan X) (t : Pair X) : Deck X := (t.1,(Y.rule (left t)).1,t.2.2)
theorem fresh_m (Y : Plan X) : Measurable Y.fresh :=
  measurable_fst.prodMk ((Y.mr.comp left_m).fst.prodMk measurable_snd.snd)

def finalBit (Y : Plan X) (a : ℕ → Toss X) (t : Pair X) :=
  if (Y.rule (left t)).2 then false else Toss.deckBit a (Y.fresh t)

def chargeAt (Y : Plan X) (x : X) (u : ℝ) := Y.charge x (Y.rule (x,u)).1

def finalCost (Y : Plan X) (a : ℕ → Toss X) (t : Pair X) :=
  Y.chargeAt t.1 t.2.1 + if (Y.rule (left t)).2 then 0 else Toss.deckCost a (Y.fresh t)

theorem finalBit_m (Y : Plan X) (a : ℕ → Toss X) : Measurable (Y.finalBit a) :=
  Measurable.ite ((Y.mr.comp left_m).snd (measurableSet_singleton true))
    measurable_const ((Toss.deckBit_m a).comp Y.fresh_m)

theorem chargeAt_m (Y : Plan X) : Measurable (Function.uncurry Y.chargeAt) :=
  Y.mc.comp (measurable_fst.prodMk Y.mr.fst)

theorem finalCost_m (Y : Plan X) (a : ℕ → Toss X) : Measurable (Y.finalCost a) :=
  (Y.chargeAt_m.comp left_m).add (Measurable.ite
    ((Y.mr.comp left_m).snd (measurableSet_singleton true))
    measurable_const ((Toss.deckCost_m a).comp Y.fresh_m))

def restore (Y : Plan X) (a : ℕ → Toss X) :=
  encode seeds (Y.finalBit a) (Y.finalCost a) (Y.finalBit_m a) (Y.finalCost_m a)

def freq (Y : Plan X) (x : X) (j : ℕ) := seedLaw.real {u | Y.rule (x,u) = (j,false)}

theorem fail_integral (Y : Plan X) (x : X) (V : ℕ → ℝ≥0∞) :
    (∫⁻ u, (if (Y.rule (x,u)).2 then 0 else V (Y.rule (x,u)).1) ∂seedLaw) =
      ∑' j, V j * ENNReal.ofReal (Y.freq x j) := by
  have h : Measurable (fun u => Y.rule (x,u)) :=
    Y.mr.comp (measurable_const.prodMk measurable_id)
  let D := {u | (Y.rule (x,u)).2 = false}
  have hd : MeasurableSet D := h.snd (measurableSet_singleton false)
  have e (u : ℝ) : (if (Y.rule (x,u)).2 then (0:ℝ≥0∞) else V (Y.rule (x,u)).1) =
      D.indicator (fun t => V (Y.rule (x,t)).1) u := by
    cases h : (Y.rule (x,u)).2 <;> simp [D,indicator,h]
  simp_rw [e]
  rw [split_levels _ hd h.fst V]
  refine tsum_congr fun j => ?_
  rw [freq,ofReal_measureReal]
  congr 2
  ext u
  simp [D,Prod.ext_iff,and_comm]

end Plan

theorem restore_runs [Nonempty Q]
    (hS : ∀ᵐ u ∂seedLaw, S.RunsLE f (x,u) (Y.rule (x,u)) (Y.chargeAt x u))
    (ha : ∀ i, Runs (P i) f x (a i)) :
    Runs (restore S P) f x (Y.restore a) := by
  have h : ∀ᵐ u ∂seedLaw, ∀ i, (P i).RunsLE f (x,u) ((a i).bit (x,u)) ((a i).cost (x,u)) :=
    ae_all_iff.mpr ha
  refine encode_runs ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hS,
    measurePreserving_snd.quasiMeasurePreserving.ae h] with t u v
  have w : (S.pre left left_m).RunsLE f (x,t) (Y.rule (x,t.1)) (Y.chargeAt x t.1) := u
  refine w.bind (q:=after P) (m:=if (Y.rule (x,t.1)).2 then 0 else
    Toss.deckCost a (Y.fresh (x,t))) ?_
  change (continueWith P (Y.rule (x,t.1))).RunsLE _ _ _ _
  cases hh : (Y.rule (x,t.1)).2
  · simp only [continueWith,hh,Plan.finalBit,left,Bool.false_eq_true,ite_false]
    exact v (Y.rule (x,t.1)).1
  · simp only [continueWith,hh,Plan.finalBit,left,ite_true]
    exact (Program.runs_pure Q f measurable_const _).le

end GaussianTilts.Latency.Bounded
