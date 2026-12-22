module

public import GaussianTilts.LocalSelected

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Interface for latent sampling, and the deterministic implementation
of the interior forward draw on a finite-product tape. -/

variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {δ : ℝ} {l : Space d → β → ℝ}

structure Source (d : ℕ) (β T : Type*) [MeasurableSpace β] [MeasurableSpace T] where
  draw : Space d → T → β
  work : Space d → T → ℕ
  measurableDraw : Measurable (Function.uncurry draw)
  measurableWork : Measurable (Function.uncurry work)

abbrev InteriorTape (d : ℕ) (T : Type*) := ℕ × T × Tests d × Sheets d
abbrev ForwardTape (d : ℕ) (T : Type*) := Space d × InteriorTape d T
abbrev interiorLaw (d : ℕ) (μ : Measure T) := (intervalLaw d (lastLevel d)).prod
  (μ.prod ((testsLaw d).prod (sheetsLaw d)))
abbrev forwardLaw (d : ℕ) (μ : Measure T) := (gaussian d).prod (interiorLaw d μ)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem initialCenter_measurable {p : Ω → Pair d} {j : Ω → ℕ}
    (i : ℕ) (hp : Measurable p) (hj : Measurable j) :
    Measurable (fun x => initialCenter (p x) i (j x)) :=
  indexed (f := fun k x => initialCenter (p x) i k) hj
    (fun k => (initialCenter_cont i k).measurable.comp hp)

namespace Source
variable (D : Source d β T)

def Exact (ν : Measure β) (μ : Measure T) (l : Space d → β → ℝ) : Prop :=
  ∀ u, MeasurePreserving (D.draw u) μ (ν.tilted (l u))

def Cost (μ : Measure T) (r B : ℝ) : Prop :=
  ∀ u, (∫⁻ t, ENNReal.ofReal ((D.work u t:ℝ)^r) ∂μ) ≤ ENNReal.ofReal (B^r)

def point (p : Pair d) (x : InteriorTape d T) :=
  D.draw (initialCenter p (lastLevel d) x.1) x.2.1

def pointWork (p : Pair d) (x : InteriorTape d T) :=
  D.work (initialCenter p (lastLevel d) x.1) x.2.1

def interiorLevel (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (x : InteriorTape d T) :=
  firstStop l δ p (lastLevel d) x.1 (D.point p x) x.2.2.1

def interiorScore (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (x : InteriorTape d T) :=
  selectedScore l δ p x.1 (D.point p x) x.2.2.1 x.2.2.2

def interiorWork (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (x : InteriorTape d T) :=
  D.pointWork p x + workCap (D.interiorLevel l δ p x)

theorem draw_measurable {u : Ω → Space d} {t : Ω → T} (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun x => D.draw (u x) (t x)) :=
  D.measurableDraw.comp (f := fun x => (u x,t x)) (hu.prodMk ht)

theorem work_measurable {u : Ω → Space d} {t : Ω → T} (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun x => D.work (u x) (t x)) :=
  D.measurableWork.comp (f := fun x => (u x,t x)) (hu.prodMk ht)

theorem point_measurable {p : Ω → Pair d} {x : Ω → InteriorTape d T}
    (hp : Measurable p) (hx : Measurable x) : Measurable (fun w => D.point (p w) (x w)) :=
  D.draw_measurable (initialCenter_measurable _ hp hx.fst) hx.snd.fst

theorem pointWork_measurable {p : Ω → Pair d} {x : Ω → InteriorTape d T}
    (hp : Measurable p) (hx : Measurable x) : Measurable (fun w => D.pointWork (p w) (x w)) :=
  D.work_measurable (initialCenter_measurable _ hp hx.fst) hx.snd.fst

theorem interiorLevel_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    {p : Ω → Pair d} {x : Ω → InteriorTape d T} (hp : Measurable p) (hx : Measurable x) :
    Measurable (fun w => D.interiorLevel l δ (p w) (x w)) :=
  firstStop_measurable hl δ _ hp hx.fst (D.point_measurable hp hx) hx.snd.snd.fst

theorem interiorScore_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    {p : Ω → Pair d} {x : Ω → InteriorTape d T} (hp : Measurable p) (hx : Measurable x) :
    Measurable (fun w => D.interiorScore l δ (p w) (x w)) :=
  selectedScore_measurable hl δ hp hx.fst (D.point_measurable hp hx) hx.snd.snd.fst hx.snd.snd.snd

theorem interiorWork_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    {p : Ω → Pair d} {x : Ω → InteriorTape d T} (hp : Measurable p) (hx : Measurable x) :
    Measurable (fun w => D.interiorWork l δ (p w) (x w)) :=
  (D.pointWork_measurable hp hx).add ((show Measurable workCap from Measurable.of_discrete).comp
    (D.interiorLevel_measurable hl δ hp hx))

theorem interiorLevel_le (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (x : InteriorTape d T) :
    D.interiorLevel l δ p x ≤ lastLevel d := firstStop_le _ _ _ _ _ _ _

theorem interiorScore_pos (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (x : InteriorTape d T) :
    0 < D.interiorScore l δ p x := selectedScore_pos _ _ _ _ _ _ _

theorem interiorLog_bound (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (x : InteriorTape d T) :
    |Real.log (D.interiorScore l δ p x)| ≤ logBox d := selectedLog_bound _ _ _ _ _ _ _

theorem interiorLog_integrable [IsProbabilityMeasure μ]
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) (p : Pair d) :
    Integrable (fun x => Real.log (D.interiorScore l δ p x)) (interiorLaw d μ) := by
  refine Integrable.of_bound (D.interiorScore_measurable hl δ measurable_const
    measurable_id).log.aestronglyMeasurable (logBox d) (Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs]
  exact D.interiorLog_bound _ _ _ _

end Source
end GaussianTilts.Local
