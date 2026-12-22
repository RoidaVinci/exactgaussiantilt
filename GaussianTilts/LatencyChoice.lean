module

public import GaussianTilts.LatencyMoment
public import GaussianTilts.LatencyLottery

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

variable {Q X : Type} [MeasurableSpace Q] [MeasurableSpace X]
    {f : Q → ℝ} {x : X} {a : ℕ → Toss X} {P : ℕ → Job Q X}

abbrev Deck (X : Type) := X × ℕ × ℝ

def route (P : ℕ → Job Q X) (i : ℕ) : Program Q (Deck X) Bool :=
  (P i).pre (fun p => (p.1,p.2.2)) (measurable_fst.prodMk measurable_snd.snd)

def mix (μ : Measure ℕ) [IsProbabilityMeasure μ] (P : ℕ → Job Q X) : Job Q X :=
  encodeCode (μ.prod seedLaw)
    (Program.select (fun p => p.2.1) measurable_snd.fst (route P))

namespace Toss

def deckBit (a : ℕ → Toss X) (p : Deck X) := (a p.2.1).bit (p.1,p.2.2)
def deckCost (a : ℕ → Toss X) (p : Deck X) := (a p.2.1).cost (p.1,p.2.2)

theorem deckBit_m (a : ℕ → Toss X) : Measurable (deckBit a) := by
  have h : Measurable (fun p : ℕ × X × ℝ => (a p.1).bit p.2) :=
    measurable_from_prod_countable_right fun i => (a i).mb
  exact h.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem deckCost_m (a : ℕ → Toss X) : Measurable (deckCost a) := by
  have h : Measurable (fun p : ℕ × X × ℝ => (a p.1).cost p.2) :=
    measurable_from_prod_countable_right fun i => (a i).mc
  exact h.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

def mix (μ : Measure ℕ) [IsProbabilityMeasure μ] (a : ℕ → Toss X) : Toss X :=
  encode (μ.prod seedLaw) (deckBit a) (deckCost a) (deckBit_m a) (deckCost_m a)

theorem mix_win (p : ℕ → ℝ) [IsProbabilityMeasure (discrete p)] (a : ℕ → Toss X) (x : X) :
    ENNReal.ofReal ((mix (discrete p) a).win x) =
      ∑' i, ENNReal.ofReal (p i) * ENNReal.ofReal ((a i).win x) := by
  have hm : Measurable (fun t : ℕ × ℝ => flag (deckBit a (x,t) = true)) :=
    flag_m (((deckBit_m a).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton true))
  rw [mix,encode_win,lintegral_prod _ hm.aemeasurable,discrete_integral]
  exact tsum_congr fun i => congrArg (_ * ·) ((a i).win_flag x)

theorem mix_M (μ : Measure ℕ) [IsProbabilityMeasure μ] {u v : ℝ} {w : ℝ≥0∞}
    (h : ∀ i, (a i).M x u v ≤ w) : (mix μ a).M x u v ≤ w := by
  have hm : Measurable (fun t : ℕ × ℝ => price u v (deckCost a (x,t)) (deckBit a (x,t))) := by
    simpa only [Function.comp_def,id_eq] using
      (measurable_of_countable (fun p : ℕ × Bool => price u v p.1 p.2)).comp
        (((deckCost_m a).prodMk (deckBit_m a)).comp
          ((measurable_const (a:=x)).prodMk (measurable_id : Measurable (id : ℕ × ℝ → _))))
  rw [mix,encode_M,lintegral_prod _ hm.aemeasurable]
  change (∫⁻ i, (a i).M x u v ∂μ) ≤ w
  simpa using lintegral_mono (μ:=μ) (f:=fun i => (a i).M x u v) (g:=fun _ => w) h

end Toss

theorem mix_runs (μ : Measure ℕ) [IsProbabilityMeasure μ] (h : ∀ i, Runs (P i) f x (a i)) :
    Runs (mix μ P) f x (Toss.mix μ a) := by
  have H : ∀ᵐ u ∂seedLaw, ∀ i, (P i).RunsLE f (x,u) ((a i).bit (x,u)) ((a i).cost (x,u)) :=
    ae_all_iff.mpr h
  refine encode_runs ?_
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae H] with t ht
  exact ht t.1

end GaussianTilts.Latency.Bounded
