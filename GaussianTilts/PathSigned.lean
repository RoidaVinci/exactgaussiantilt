module

public import GaussianTilts.RecordProject
public import GaussianTilts.PathFull

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Path

/-! Pair the same path implementation with its oracle-negated copy.
We keep the deterministic score multiplier public. Its logarithm pays
for both loss constants and a further allowance a. -/

open Allocation

variable {d : ℕ} {B ξ r L C a : ℝ} {f : Space d → ℝ}

theorem neg_observed (hf : IsObserved B ξ f) : IsObserved B ξ (-f) := by
  obtain ⟨hm,g,hg,hc⟩ := hf
  refine ⟨hm.neg,-g,LipschitzWith.neg hg,fun x => ?_⟩
  simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (g x)] using hc x

def pairCap (L a : ℝ) := Real.exp (a + 2*L) * (Real.exp L * Real.exp L)
def pairCharge (L a C : ℝ) := pairCap L a * (Real.exp L * C + Real.exp L * C)

theorem pairCap_pos (L a : ℝ) : 0 < pairCap L a := by unfold pairCap; positivity

theorem pairCharge_nonneg (L a : ℝ) (hC : 0 ≤ C) : 0 ≤ pairCharge L a C := by
  unfold pairCharge
  have := pairCap_pos L a
  positivity

def Paired (d : ℕ) (B ξ r L C a : ℝ) : Prop :=
  ∃ (Z U V : Type) (_ : MeasurableSpace Z) (_ : MeasurableSpace U) (_ : MeasurableSpace V)
    (_ : Inhabited Z) (_ : StandardBorelSpace Z) (_ : StandardBorelSpace U)
    (_ : StandardBorelSpace V) (P : Measure Z) (μ : Measure U) (ν : Measure V)
    (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
    (e : Z → Space d) (D : Routines (Space d) Z U V), Measurable e ∧
    ∀ (f : Space d → ℝ), IsObserved B ξ f →
      ∃ M : Operations Z U V, D.Implements f M P μ ν ∧ M.ReverseLaw P μ ν ∧
        M.K ≤ pairCap L a ∧
        M.LogFloor P μ (fun z => Real.log (M.T z) - (logZ f + logZ (-f)) + a) ∧
        M.normalizer P = Real.exp (logZ f + logZ (-f)) ∧
        (M.targetLaw P).map e = target f ∧
        queryCost ν M.reverseWork r ≤ ENNReal.ofReal (C + C) ∧
        M.weightedForward P μ r ≤ ENNReal.ofReal (pairCharge L a C)

theorem paired_law {Z F R : Type} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
    {P : Measure Z} [IsProbabilityMeasure P] {e : Z → Space d}
    (he : MeasurePreserving e P (gaussian d)) (hf : IsObserved B ξ f)
    (M : Operations (Z × Z) F R) (hT : ∀ z, M.T z = Real.exp (f (e z.1) + (-f) (e z.2))) :
    M.normalizer (P.prod P) = Real.exp (logZ f + logZ (-f)) ∧
    (M.targetLaw (P.prod P)).map (e ∘ Prod.fst) = target f := by
  have hn := neg_observed hf
  have hi : Integrable (fun z => Real.exp ((-f) (e z))) P :=
    (he.integrable_comp hn.1.exp.aestronglyMeasurable).mpr hn.integrable_exp
  constructor
  · rw [M.normalizer_product (u := f ∘ e) (v := (-f) ∘ e) hT, Real.exp_add,
      logZ,logZ,Real.exp_log (integral_exp_pos hf.integrable_exp),
      Real.exp_log (integral_exp_pos hn.integrable_exp)]
    exact congrArg₂ (· * ·) (exp_integral_map he hf.1) (exp_integral_map he hn.1)
  · rw [← Measure.map_map he.measurable measurable_fst,
      M.first_factor (hf.1.comp he.measurable) (hn.1.comp he.measurable) hi hT]
    exact tilted_map he hf.1

theorem Full.paired (h : Full d B ξ r L C) (hr : 1 ≤ r)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (ha : 0 ≤ a) : Paired d B ξ r L C a := by
  obtain ⟨Z,U,V,_,_,_,_,_,_,_,P,μ,ν,_,_,_,e,D,he,hD⟩ := h
  let c := Real.exp (a + 2*L)
  have hc : 1 ≤ c := Real.one_le_exp (by linarith)
  let X : Z × Z → Space d := e ∘ Prod.fst
  let Y : Z × Z → Space d := e ∘ Prod.snd
  have hx : Measurable X := he.measurable.comp measurable_fst
  have hy : Measurable Y := he.measurable.comp measurable_snd
  let t := endpointProgram X Y (fun _ => 0) hx hy measurable_const
  refine ⟨Z × Z,U × U,V × V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,P.prod P,μ.prod μ,ν.prod ν,inferInstance,
    inferInstance,inferInstance,X,(D.merge D.negate c).assemble t,hx,?_⟩
  intro f hf
  obtain ⟨M,hm,hR,hK,hG,hU,hV⟩ := hD f hf
  obtain ⟨N,hn,hS,hK',hG',hU',hV'⟩ := hD (-f) (neg_observed hf)
  let T := fun z => Real.exp (f (X z) + (-f) (Y z))
  have hT : ∀ z, 0 < T z := fun _ => Real.exp_pos _
  have ht : Measurable T := ((hf.1.comp hx).add (hf.1.neg.comp hy)).exp
  let H := M.merge N c hc T hT ht
  have hi : c * (M.K * N.K) ≤ pairCap L a :=
    mul_le_mul_of_nonneg_left (mul_le_mul hK hK' N.kPos.le (Real.exp_pos _).le)
      (zero_lt_one.trans_le hc).le
  have hA := paired_law he hf H (fun _ => rfl)
  refine ⟨H, (hm.merge hn.negate hc hT ht).implements ?_,hR.merge hS hc hT ht,hi,?_,
    hA.1,hA.2,?_,?_⟩
  · refine Eventually.of_forall fun z => ?_
    change (endpointProgram X Y (fun _ => 0) hx hy measurable_const).RunsLE f z
      (Real.exp (f (X z) + (-f) (Y z))) 2
    simpa only [add_zero] using endpointProgram_runs f hx hy
      (measurable_const (a := (0:ℝ))) z
  · have h₁ : M.LogFloor P μ (fun z => f (e z) - logZ f - L) := Eventually.of_forall hG
    have h₂ : N.LogFloor P μ (fun z => (-f) (e z) - logZ (-f) - L) :=
      Eventually.of_forall hG'
    filter_upwards [h₁.merge h₂ hc hT ht] with z hz
    refine ⟨hz.1,le_trans (le_of_eq ?_) hz.2⟩
    simp only [H,Operations.merge,T,X,Y,Function.comp_apply,c,Real.log_exp]
    ring
  · rw [ENNReal.ofReal_add hC hC]
    exact (M.merge_reverse_cost N hc hT ht hr).trans (add_le_add hU hU')
  · have h₀ : 0 ≤ Real.exp L * C := by positivity
    rw [pairCharge,ENNReal.ofReal_mul (pairCap_pos _ _).le,ENNReal.ofReal_add h₀ h₀]
    exact (hR.merge_weighted hS hc hT ht hr).trans
      (mul_le_mul' (ENNReal.ofReal_mono hi) (add_le_add hV hV'))

end GaussianTilts.Path
