module

public import GaussianTilts.LatencyMoment
public import GaussianTilts.LatencyAccept

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

/-! An independent fair coin replaces any result by true half the time. -/

variable {Q X : Type} [MeasurableSpace Q] [MeasurableSpace X]
    {f : Q → ℝ} {x : X} {a : Toss X} {P : Job Q X}

abbrev Pad (X : Type) := X × ℝ × unitInterval
abbrev padLaw := seedLaw.prod (volume : Measure unitInterval)
def raw (t : Pad X) := (t.1,t.2.1)
theorem raw_m : Measurable (raw (X:=X)) := measurable_fst.prodMk measurable_snd.fst

def half (b : Bool) (u : unitInterval) :=
  if (u:ℝ) ≤ 1/2 then true else b
theorem half_m : Measurable (Function.uncurry half) :=
  Measurable.ite (measurableSet_le (measurable_subtypeVal.comp measurable_snd) measurable_const)
    measurable_const measurable_fst

theorem half_integral (b : Bool) :
    (∫⁻ u, flag (half b u = true)) =
      ENNReal.ofReal (1/2) + flag (b = true) * ENNReal.ofReal (1/2) := by
  cases b
  · have h : ∀ u, half false u = true ↔ (u:ℝ) ≤ 1/2 := by intro u; simp [half]
    simp_rw [h]
    rw [toss_mass (by constructor <;> norm_num)]
    simp [flag]
  · simp only [half,ite_self,flag_yes trivial,lintegral_const,measure_univ,mul_one,one_mul,
      ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num

def dilute (P : Job Q X) : Job Q X :=
  encodeCode padLaw ((P.pre raw raw_m).map
    (fun p => half p.2 p.1.2.2) (half_m.comp (measurable_snd.prodMk measurable_fst.snd.snd)))

namespace Toss

def padBit (a : Toss X) (t : Pad X) := half (a.bit (raw t)) t.2.2
theorem padBit_m (a : Toss X) : Measurable (a.padBit) :=
  half_m.comp ((a.mb.comp raw_m).prodMk measurable_snd.snd)
def dilute (a : Toss X) : Toss X :=
  encode padLaw a.padBit (a.cost ∘ raw) a.padBit_m (a.mc.comp raw_m)

theorem dilute_win (a : Toss X) (x : X) : a.dilute.win x = (1+a.win x)/2 := by
  apply (ENNReal.ofReal_eq_ofReal_iff (win_nonneg _ _)
    (by have := a.win_nonneg x; positivity)).mp
  have hm : Measurable (fun p : ℝ × unitInterval => flag (a.padBit (x,p) = true)) :=
    flag_m ((a.padBit_m.comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton true))
  rw [dilute, encode_win, lintegral_prod _ hm.aemeasurable]
  simp only [padBit,raw,half_integral]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,a.win_flag,
    ← ENNReal.ofReal_mul (a.win_nonneg _),← ENNReal.ofReal_add (by norm_num)
      (mul_nonneg (a.win_nonneg x) (by norm_num))]
  congr 1
  ring

theorem dilute_M (a : Toss X) (x : X) (u : ℝ) : a.dilute.M x u 0 = a.M x u 0 := by
  rw [dilute,encode_M,M]
  simp only [price_zero,Function.comp_apply,raw]
  exact measurePreserving_fst.lintegral_comp
    ((measurable_of_countable (fun n : ℕ => xp (u*n))).comp (a.cost_m x))

end Toss

theorem dilute_runs [Nonempty Q] (h : Runs P f x a) :
    Runs (dilute P) f x a.dilute := by
  refine encode_runs ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h] with t ht
  have u : (P.pre raw raw_m).RunsLE f (x,t) (a.bit (raw (x,t))) (a.cost (raw (x,t))) := ht
  exact u.map (g:=fun p => half p.2 p.1.2.2)
    (half_m.comp (measurable_snd.prodMk measurable_fst.snd.snd))

end GaussianTilts.Latency.Bounded
