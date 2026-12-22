module

public import GaussianTilts.LatencyRepeat

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Bounded

abbrev Trial (d : ℕ) (X : Type) [MeasurableSpace X] :=
  Program (Space d) X (Unit ⊕ Space d)

structure Attempt (d : ℕ) (X : Type) [MeasurableSpace X] where
  ok : Set X
  out : X → Space d
  work : X → ℕ
  mo : MeasurableSet ok
  my : Measurable out
  mw : Measurable work

namespace Attempt
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {d : ℕ} {μ : Measure X} {ν : Measure Y} {f : Space d → ℝ}
    {P : Trial d X} {Q : Trial d Y} {A : Attempt d X} {B : Attempt d Y}

def event (A : Attempt d X) (S : Set (Space d)) := A.ok ∩ A.out ⁻¹' S
theorem me (A : Attempt d X) {S : Set (Space d)} (hS : MeasurableSet S) :
    MeasurableSet (A.event S) := A.mo.inter (A.my hS)

def executes (A : Attempt d X) (P : Trial d X) (μ : Measure X) (f : Space d → ℝ) :=
  ∀ᵐ x ∂μ, P.RunsLE f x (Program.answer A.ok A.out x) (A.work x)

def cost (A : Attempt d X) (μ : Measure X) (v : ℝ) :=
  ∫⁻ x, Retry.charge A.work v x ∂μ

def join (A : Attempt d X) (B : Attempt d Y) : Attempt d (X ⊕ Y) where
  ok := {t | Sum.elim (· ∈ A.ok) (· ∈ B.ok) t}
  out := Sum.elim A.out B.out
  work := Sum.elim A.work B.work
  mo := measurableSet_sum_iff.mpr ⟨A.mo,B.mo⟩
  my := A.my.sumElim B.my
  mw := A.mw.sumElim B.mw

/-- The first branch is chosen with probability q/(q+5) for q≥0.
The second envelope is the upper bound on the random correction. -/
def mix (q : ℝ) (μ : Measure X) (ν : Measure Y) : Measure (X ⊕ Y) :=
  (ENNReal.ofReal q+5)⁻¹ •
    (ENNReal.ofReal q • μ.map Sum.inl + (5 : ℝ≥0∞) • ν.map Sum.inr)

theorem denom_pos (q : ℝ) : ENNReal.ofReal q + 5 ≠ 0 := by simp
theorem denom_fin (q : ℝ) : ENNReal.ofReal q + 5 ≠ ⊤ := by finiteness

theorem mix_apply (q : ℝ) (μ : Measure X) (ν : Measure Y)
    {T : Set (X ⊕ Y)} (hT : MeasurableSet T) :
    (ENNReal.ofReal q+5)*mix q μ ν T =
      ENNReal.ofReal q*μ (Sum.inl ⁻¹' T)+5*ν (Sum.inr ⁻¹' T) := by
  rw [mix,smul_apply,smul_eq_mul,
    ENNReal.mul_inv_cancel_left (denom_pos q) (denom_fin q),add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.map_apply measurable_inl hT,Measure.map_apply measurable_inr hT]

instance mix_probability (q : ℝ) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (mix q μ ν) where
  measure_univ := by
    apply (ENNReal.mul_right_inj (denom_pos q) (denom_fin q)).mp
    rw [mix_apply _ _ _ MeasurableSet.univ]
    simp

theorem executes.join (h : A.executes P μ f) (k : B.executes Q ν f) (q : ℝ) :
    (A.join B).executes (P.either Q) (mix q μ ν) f := by
  have hi : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
    ⟨Sum.inl_injective,measurable_inl,fun _ hs => hs.inl_image⟩
  have hj : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩
  refine Measure.ae_smul_measure (ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure (hi.ae_map_iff.mpr ?_) _,
      Measure.ae_smul_measure (hj.ae_map_iff.mpr ?_) _⟩) _
  · filter_upwards [h] with x hx
    obtain ⟨n,hn,hr⟩ := hx
    exact ⟨n,hn,hr.inl Q⟩
  · filter_upwards [k] with y hy
    obtain ⟨n,hn,hr⟩ := hy
    exact ⟨n,hn,hr.inr P⟩

theorem joined_event (A : Attempt d X) (B : Attempt d Y)
    (q : ℝ) (μ : Measure X) (ν : Measure Y) {S : Set (Space d)} (hS : MeasurableSet S) :
    (ENNReal.ofReal q+5)*mix q μ ν ((A.join B).event S) =
      ENNReal.ofReal q*μ (A.event S)+5*ν (B.event S) :=
  mix_apply q μ ν ((A.join B).me hS)

theorem joined_cost {M : ℝ≥0∞} {v : ℝ} (h : A.cost μ v ≤ M) (k : B.cost ν v ≤ M)
    (q : ℝ) : (A.join B).cost (mix q μ ν) v ≤ M := by
  have hm := Retry.charge_m (A.join B).mw v
  rw [cost,mix,lintegral_smul_measure,lintegral_add_measure,
    lintegral_smul_measure,lintegral_smul_measure,lintegral_map hm measurable_inl,
    lintegral_map hm measurable_inr]
  refine le_trans (b:=(ENNReal.ofReal q+5)⁻¹ * (ENNReal.ofReal q*M + 5*M))
    (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl h) (mul_le_mul' le_rfl k))) ?_
  rw [← add_mul,ENNReal.inv_mul_cancel_left (denom_pos q) (denom_fin q)]

end Attempt

end GaussianTilts.Latency
