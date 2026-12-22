module

public import GaussianTilts.Statements
public import GaussianTilts.StepLocalLaw
public import GaussianTilts.ProgramCore

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper
namespace Reverse

variable {d m : ℕ} {U Ω : Type} [MeasurableSpace U] [MeasurableSpace Ω]

variable {p : Slot d → ℝ × ℝ} {F : E d × U → Ω} {s : E d × Ω → ℝ}
  {μ : Measure U} {Q : Measure (Unit ⊕ (E d × Ω))} {K : ℝ}

abbrev BatchInput (d m : ℕ) (U : Type) := Batch d m × U × unitInterval
abbrev fills (d m : ℕ) :=
  (seeds.prod (Measure.pi (fun _ : Fin m => slots d))).prod (volume : Measure unitInterval)

def record (p : Slot d → ℝ × ℝ) (F : E d × U → Ω) (z : BatchInput d m U) : Stored d m Ω :=
  store F (array p z.1) z.2

def restore (p : Slot d → ℝ × ℝ) (w : E d) (a : Fill d m) : Batch d m :=
  array p (Step.Sensor.completed w a.1)

def onSuccess (p : Slot d → ℝ × ℝ) (z : (E d × Ω) × Fill d m) : Result d m Ω :=
  if threshold z.2.2 ≤ gap (restore p z.1.1 z.2 none)
  then .inr (restore p z.1.1 z.2,threshold z.2.2,.inr z.1.2)
  else .inl ()

def successTest {X : Type} (φ : X → ℝ≥0∞) : Unit ⊕ X → ℝ≥0∞ := Sum.elim (fun _ => 0) φ

theorem successTest_m {X : Type} [MeasurableSpace X] {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (successTest φ) := measurable_const.sumElim hφ

theorem array_m (hp : Measurable p) : Measurable (array (m := m) p) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).fst.prodMk (hp.comp (measurable_pi_apply i))

theorem gap_m : Measurable (gap (d := d)) :=
  measurable_snd.fst.sub measurable_snd.snd

theorem threshold_m : Measurable threshold :=
  measurable_const.add (measurable_const.mul measurable_subtypeVal)

theorem record_m (hp : Measurable p) (hF : Measurable F) :
    Measurable (record (m := m) p F) := by
  have hb : Measurable (fun z : BatchInput d m U => array p z.1) :=
    (array_m hp).comp measurable_fst
  have hw := (measurable_pi_apply none).comp hb
  have hu : Measurable (fun z : BatchInput d m U => threshold z.2.2) :=
    threshold_m.comp measurable_snd.snd
  exact hb.prodMk (hu.prodMk (Measurable.ite (measurableSet_le hu (gap_m.comp hw))
    (measurable_inr.comp (hF.comp (hw.fst.prodMk measurable_snd.fst))) measurable_const))

theorem restore_m {X : Type} [MeasurableSpace X] {w : X → E d} {a : X → Fill d m}
    (hp : Measurable p) (hw : Measurable w) (ha : Measurable a) :
    Measurable (fun x => restore p (w x) (a x)) :=
  (array_m hp).comp (Step.Sensor.completed_meas.comp (hw.prodMk ha.fst))

theorem onSuccess_m (hp : Measurable p) :
    Measurable (onSuccess (m := m) (Ω := Ω) p) := by
  have hb : Measurable (fun z : (E d × Ω) × Fill d m => restore p z.1.1 z.2) :=
    restore_m hp measurable_fst.fst measurable_snd
  have hu : Measurable (fun z : (E d × Ω) × Fill d m => threshold z.2.2) :=
    threshold_m.comp measurable_snd.snd
  exact Measurable.ite (measurableSet_le hu (gap_m.comp ((measurable_pi_apply none).comp hb)))
    (measurable_inr.comp (hb.prodMk (hu.prodMk (measurable_inr.comp measurable_fst.snd))))
    measurable_const

theorem finish_m (hp : Measurable p) :
    Measurable (Function.uncurry (finish (m := m) (Ω := Ω) p)) :=
  Program.measurable_cases (W := (Unit ⊕ (E d × Ω)) × Fill d m)
    (e := Prod.fst) (Z := Result d m Ω) (l := fun _ => Sum.inl ())
    (r := fun z => onSuccess p (z.2,z.1.2))
    measurable_fst measurable_const
    ((onSuccess_m hp).comp (measurable_snd.prodMk measurable_fst.snd))

theorem extra_m (hs : Measurable s) : Measurable (extra (m := m) s) :=
  Program.measurable_cases (W := Stored d m Ω) (e := fun z => z.2.2)
    (l := fun _ => 0) (r := fun z => s ((z.1.1 none).1,z.2))
    measurable_snd.snd measurable_const
    (hs.comp (((measurable_pi_apply none).comp measurable_fst.fst).fst.prodMk measurable_snd))

omit [MeasurableSpace Ω] in
theorem extra_nonneg (hs : ∀ z, 0 ≤ s z) (z : Stored d m Ω) : 0 ≤ extra s z := by
  unfold extra
  cases z.2.2 with
  | inl => exact le_rfl
  | inr => exact hs _

/-- Only the pilot difference is needed for the central selection law.
The threshold for activation is drawn independently in the next stage. -/
def selection (hp : Measurable p) : Step.Sensor d (ℝ × ℝ) where
  estimate z := (p z).1 - (p z).2
  threshold _ := 0.5
  hm := hp.fst.sub hp.snd
  hu := measurable_const
  band _ := by norm_num

theorem R_m : Measurable (R (d := d) (m := m)) :=
  (selection (p := Prod.snd) measurable_snd).R_meas

theorem R_pos (t : Batch d m) : 0 < R t :=
  (selection (p := Prod.snd) measurable_snd).R_pos t

end Reverse
end GaussianTilts.Paper
