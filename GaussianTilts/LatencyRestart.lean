module

public import GaussianTilts.LatencyMoment
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Bounded Allocation.Restart

/-! The work of a trial and its success bit can be arbitrarily dependent.
Independent trial tapes give a product bound through the first success,
with a separate exponential weight for successful and failed trials. -/

namespace Retry
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E : Set X} {w : X → ℕ} {u v : ℝ}

def charge (w : X → ℕ) (u : ℝ) (x : X) := xp (u*w x)

theorem charge_m (hw : Measurable w) (u : ℝ) : Measurable (charge w u) :=
  (measurable_of_countable (fun n : ℕ => xp (u*n))).comp hw

def toll (E : Set X) (w : X → ℕ) (u : ℝ) (n i : ℕ) :=
  (if i=n then E else Eᶜ).indicator (charge w u)

def accrued (E : Set X) (w : X → ℕ) (u : ℝ) (n : ℕ) (t : ℕ → X) :=
  ∏ i ∈ Finset.range (n+1), toll E w u n i (t i)

theorem toll_m (hE : MeasurableSet E) (hw : Measurable w) (u : ℝ) (n i : ℕ) :
    Measurable (toll E w u n i) := by
  apply (charge_m hw u).indicator
  split
  · exact hE
  · exact hE.compl

theorem accrued_m (hE : MeasurableSet E) (hw : Measurable w) (u : ℝ) (n : ℕ) :
    Measurable (accrued E w u n) :=
  Finset.measurable_prod _ (f:=fun i (t : ℕ → X) => toll E w u n i (t i))
    (fun i _ => (toll_m hE hw u n i).comp (measurable_pi_apply i))

theorem accrued_int (hE : MeasurableSet E) (hw : Measurable w) (u : ℝ) (n : ℕ) :
    (∫⁻ t, accrued E w u n t ∂stream μ) =
      (∫⁻ x in Eᶜ, charge w u x ∂μ)^n * (∫⁻ x in E, charge w u x ∂μ) := by
  let F := toll E w u n
  have hm : ∀ i, Measurable (F i) := toll_m hE hw u n
  have hi : iIndepFun (fun i (t : ℕ → X) => F i (t i)) (stream μ) :=
    iIndepFun_infinitePi (X:=F) hm
  have h (i : ℕ) : (∫⁻ t, F i (t i) ∂stream μ) = ∫⁻ x, F i x ∂μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).lintegral_comp (hm i)
  have e := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (n+1))
    (fun i (t : ℕ → X) => F i (t i)) hi (fun i => (hm i).comp (measurable_pi_apply _))
  refine e.trans ?_
  simp_rw [h]
  rw [Finset.prod_range_succ]
  have hlast : (∫⁻ x, F n x ∂μ) = ∫⁻ x in E, charge w u x ∂μ := by
    simp only [F,toll,ite_true,lintegral_indicator hE]
  rw [hlast]
  congr 1
  conv_rhs => rw [← Finset.card_range n,← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro i hi
  have he := (Finset.mem_range.mp hi).ne
  simp only [F,toll,he,ite_false,lintegral_indicator hE.compl]

omit [MeasurableSpace X] in
theorem accrued_stop {t : ℕ → X} (ht : t ∈ stops E) (w : X → ℕ) (u : ℝ) :
    xp (u*count E w t) = accrued E w u (index E t) t := by
  let n := index E t
  have hh := hit_index ht
  have he (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      toll E w u n i (t i) = charge w u (t i) := by
    apply indicator_of_mem
    split
    · rename_i e
      rw [e]
      exact hh.2
    · rename_i e
      have := Finset.mem_range.mp hi
      exact hh.1 i (show i < n by omega)
  have hx (m : ℕ) :
      xp (u*(∑ i ∈ Finset.range m, (w (t i):ℝ))) =
        ∏ i ∈ Finset.range m, charge w u (t i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,mul_add,← xp_mul,ih,Finset.prod_range_succ]
      rfl
  rw [count,Nat.cast_sum,hx]
  exact (Finset.prod_congr rfl he).symm

theorem sum_bound {a b : ℝ≥0∞} (h : a + 2*b ≤ 2) :
    ∑' n : ℕ, b^n*a ≤ 2 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range n, b^(i+1)*a =
        b * ∑ i ∈ Finset.range n, b^i*a := by
      simp_rw [Finset.mul_sum,pow_succ',mul_assoc]
    rw [e,pow_zero,one_mul,add_comm]
    exact (add_le_add_right (mul_le_mul_right ih b) a).trans
      ((congrArg (a+·) (mul_comm b 2)).trans_le h)

theorem work_bound (hE : MeasurableSet E) (hw : Measurable w) (hs : μ E ≠ 0)
    (h : (∫⁻ x in E, charge w u x ∂μ) + 2*(∫⁻ x in Eᶜ, charge w u x ∂μ) ≤ 2) :
    (∫⁻ t, xp (u*count E w t) ∂stream μ) ≤ 2 := by
  refine le_trans (b:=(∫⁻ t, ∑' n, accrued E w u n t ∂stream μ)) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [stops_ae μ hE hs] with t ht
    rw [accrued_stop ht]
    exact le_tsum (fun n => accrued E w u n t) (index E t)
  · rw [lintegral_tsum (fun i => (accrued_m hE hw u i).aemeasurable)]
    simp_rw [accrued_int hE hw]
    exact sum_bound h

end Retry

end GaussianTilts.Latency
