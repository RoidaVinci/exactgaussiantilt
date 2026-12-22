module

public import GaussianTilts.LatencyAttempt
public import GaussianTilts.LatencyAccept

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

/-! A proposed output with a bounded nonnegative weight is accepted
using one independent uniform variate. The uniform variate is free. -/

abbrev Bid (d : ℕ) := Unit ⊕ (Space d × ℝ)
abbrev Proposal (d : ℕ) (X : Type) [MeasurableSpace X] :=
  Program (Space d) X (Bid d)

namespace Attempt
variable {X : Type} [MeasurableSpace X] {d : ℕ}
    {μ : Measure X} {f : Space d → ℝ}

def offers (A : Attempt d X) (v : X → ℝ) (P : Proposal d X)
    (μ : Measure X) (f : Space d → ℝ) :=
  ∀ᵐ x ∂μ, P.RunsLE f x (Program.answer A.ok (fun y => (A.out y,v y)) x) (A.work x)

def thin (A : Attempt d X) (v : X → ℝ) (hv : Measurable v) (b : ℝ) :
    Attempt d (X × unitInterval) where
  ok := {t | t.1 ∈ A.ok ∧ (t.2:ℝ) ≤ v t.1/b}
  out := fun t => A.out t.1
  work := fun t => A.work t.1
  mo := (measurable_fst A.mo).inter (measurableSet_le
    (measurable_subtypeVal.comp measurable_snd) ((hv.comp measurable_fst).div_const _))
  my := A.my.comp measurable_fst
  mw := A.mw.comp measurable_fst

def decideBid (b : ℝ) (t : (X × unitInterval) × Bid d) : Unit ⊕ Space d :=
  Sum.elim (fun _ => .inl ()) (fun p =>
    if (t.1.2:ℝ) ≤ p.2/b then .inr p.1 else .inl ()) t.2

theorem decideBid_m (b : ℝ) : Measurable (decideBid (X:=X) (d:=d) b) := by
  apply Program.measurable_cases (Z:=Unit ⊕ Space d) (W:=(X × unitInterval) × Bid d) (e:=Prod.snd)
    (l:=fun _ => .inl ()) (r:=fun p =>
      if (p.1.1.2:ℝ) ≤ p.2.2/b then .inr p.2.1 else .inl ()) measurable_snd measurable_const
  exact Measurable.ite (measurableSet_le (measurable_subtypeVal.comp measurable_fst.fst.snd)
    (measurable_snd.snd.div_const _)) (measurable_inr.comp measurable_snd.fst) measurable_const

def accept (P : Proposal d X) (b : ℝ) : Trial d (X × unitInterval) :=
  (P.pre Prod.fst measurable_fst).map (decideBid b) (decideBid_m b)

theorem thin_exec {A : Attempt d X} {P : Proposal d X} {v : X → ℝ}
    (ho : A.offers v P μ f) (hv : Measurable v) (b : ℝ) :
    (A.thin v hv b).executes (accept P b) (μ.prod volume) f := by
  have hm : MeasurePreserving Prod.fst (μ.prod (volume : Measure unitInterval)) μ :=
    measurePreserving_fst
  filter_upwards [hm.quasiMeasurePreserving.ae ho] with t ht
  have hr := (Program.RunsLE.pre measurable_fst (w:=t) ht).map (decideBid_m b)
  have he : decideBid b (t,Program.answer A.ok (fun y => (A.out y,v y)) t.1) =
      Program.answer (A.thin v hv b).ok (A.thin v hv b).out t := by
    by_cases h : t.1 ∈ A.ok
    · simp [decideBid,thin,Program.answer,h]
    · simp [decideBid,thin,Program.answer,h]
  rw [he] at hr
  exact hr

theorem thin_cost (A : Attempt d X) (μ : Measure X) {v : X → ℝ}
    (hv : Measurable v) (b u : ℝ) :
    (A.thin v hv b).cost (μ.prod volume) u = A.cost μ u :=
  measurePreserving_fst.lintegral_comp (Retry.charge_m A.mw u)

theorem thin_law (A : Attempt d X) (μ : Measure X) {v : X → ℝ} {b : ℝ}
    (hv : Measurable v) (hb : 0 < b) (he : ∀ x ∈ A.ok, v x ∈ Icc 0 b)
    {S : Set (Space d)} (hS : MeasurableSet S) :
    ENNReal.ofReal b * (μ.prod volume) ((A.thin v hv b).event S) =
      ∫⁻ x in A.event S, ENNReal.ofReal (v x) ∂μ := by
  have hm := (A.thin v hv b).me hS
  let p := fun t => t ∈ (A.thin v hv b).event S
  change ENNReal.ofReal b * (μ.prod volume) {x | p x} = _
  rw [← flag_integral (P:=p) hm,lintegral_prod _ (flag_m (P:=p) hm).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator (A.me hS)]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ A.event S
  · rw [indicator_of_mem h]
    have hp : v x / b ∈ Icc 0 1 :=
      ⟨div_nonneg (he x h.1).1 hb.le,(div_le_one hb).mpr (he x h.1).2⟩
    have he' (y : unitInterval) :
        flag (p (x,y)) =
          flag ((y:ℝ) ≤ v x/b) := by
      simp [p,event,thin,h.1,show A.out x ∈ S from h.2]
    simp_rw [he',toss_mass hp]
    rw [← ENNReal.ofReal_mul hb.le,mul_div_cancel₀ _ hb.ne']
  · rw [indicator_of_notMem h]
    have he' (y : unitInterval) : ¬ p (x,y) :=
      fun hy => h ⟨hy.1.1,hy.2⟩
    simp_rw [flag_no (he' _),lintegral_zero,mul_zero]

end Attempt

end GaussianTilts.Latency
