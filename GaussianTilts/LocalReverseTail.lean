module

public import GaussianTilts.LocalDrawSigns

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! A concrete reverse tail: an independent exchange draw, a private
uniform, and the same finite first-stop experiment as in the forward law. -/

open scoped Classical
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T}
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ} {g : Pair d × ℝ → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω]

def exchangeAt (l : Space d → β → ℝ) (i j : ℕ) (p : Pair d) (v w : β) :=
  exchangeCoin (initialPotential l i j p) (l (center p i j)) v w

theorem field_measurable (hl : Measurable (Function.uncurry l)) {u : Ω → Space d}
    {v : Ω → β} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => l (u x) (v x)) :=
  hl.comp (f := fun x => (u x,v x)) (hu.prodMk hv)

theorem exchangeAt_measurable (hl : Measurable (Function.uncurry l)) (i j : ℕ)
    {p : Ω → Pair d} {v w : Ω → β} (hp : Measurable p)
    (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => exchangeAt l i j (p x) (v x) (w x)) := by
  have ha := (initialCenter_cont i j).measurable.comp hp
  have hb := (center_cont i j).measurable.comp hp
  exact (((((field_measurable hl ha hv).sub (field_measurable hl hb hv)).add
    (field_measurable hl hb hw)).sub (field_measurable hl ha hw)).sub measurable_const).exp

theorem retention_measurable {p u : Ω → ℝ} (hp : Measurable p) (hu : Measurable u) :
    MeasurableSet {x | u x ∈ Set.Ioc 0 (p x)} :=
  (measurableSet_lt measurable_const hu).inter (measurableSet_le hu hp)

theorem stopEvent_measurable_comp (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) {p : Ω → Pair d} {v : Ω → β} {a : Ω → Tests d} (hp : Measurable p)
    (hv : Measurable v) (ha : Measurable a) :
    MeasurableSet {x | a x ∈ stopEvent l δ (p x) i j (v x)} :=
  (firstStop_measurable_at hl δ i j hp hv ha) (measurableSet_singleton i)

namespace Source
variable (D : Source d β T)

def tailEvent (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (p : Pair d) (v : β) : Set (TailTape d T) :=
  {t | inside p ∧ t.2.1 ∈ Set.Ioc 0 (exchangeAt l i j p v
      (D.draw (initialCenter p i j) t.1)) ∧ t.2.2 ∈ stopEvent l δ p i j v}

theorem tailEvent_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) {p : Ω → Pair d} {v : Ω → β} {t : Ω → TailTape d T}
    (hp : Measurable p) (hv : Measurable v) (ht : Measurable t) :
    MeasurableSet {x | t x ∈ D.tailEvent l δ i j (p x) (v x)} := by
  have hw := D.draw_measurable ((initialCenter_cont i j).measurable.comp hp) ht.fst
  exact (hp (inside_measurable d)).inter ((retention_measurable
    (exchangeAt_measurable hl i j hp hv hw) ht.snd.fst).inter
      (stopEvent_measurable_comp hl δ i j hp hv ht.snd.snd))

theorem tailEvent_at (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ)
    (p : Pair d) (v : β) : MeasurableSet (D.tailEvent l δ i j p v) :=
  D.tailEvent_measurable hl δ i j (p := fun _ => p) (v := fun _ => v)
    measurable_const measurable_const measurable_id

def tailReport (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ) (g : Pair d × ℝ → ℝ≥0∞)
    (x : Joint d (rows i) β) : TailTape d T → ℝ≥0∞ :=
  (D.tailEvent l δ i j x.1 x.2.1).indicator
    (fun _ => g (x.1,jointScore l δ i j x))

theorem tailReport_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g) {x : Ω → Joint d (rows i) β}
    {t : Ω → TailTape d T} (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun ω => D.tailReport l δ i j g (x ω) (t ω)) := by
  simp only [tailReport, Set.indicator_apply]
  exact Measurable.ite (D.tailEvent_measurable hl δ i j hx.fst hx.snd.fst ht)
    (hg.comp (hx.fst.prodMk ((jointScore_measurable hl δ i j).comp hx))) measurable_const

variable {D}
theorem tailEvent_measure (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hi : i ≤ lastLevel d) (j : ℕ) {p : Pair d}
    (hp : inside p) (v : β) :
    tailLaw d μ (D.tailEvent l δ i j p v) =
    exchangeMass ν (initialPotential l i j p) (l (center p i j)) v *
      ENNReal.ofReal (stopMass l δ p i j v) := by
  let u := initialCenter p i j
  have hm : Measurable (fun w => ENNReal.ofReal (exchangeAt l i j p v w)) :=
    (exchangeAt_measurable H.measurable i j (p := fun _ => p) (v := fun _ => v)
      measurable_const measurable_const measurable_id).ennreal_ofReal
  rw [tailLaw, Measure.prod_apply (D.tailEvent_at H.measurable δ i j p v)]
  have he (t : T) : Prod.mk t ⁻¹' D.tailEvent l δ i j p v =
      Set.Ioc 0 (exchangeAt l i j p v (D.draw u t)) ×ˢ stopEvent l δ p i j v := by
    ext1 y
    simp only [Set.mem_preimage, tailEvent, Set.mem_ofPred_eq, hp, true_and, Set.mem_prod]
    rfl
  have hv (t : T) := exchange_valid (centers_close H hd hξ hp i j) v (D.draw u t)
  have hi' (t : T) : exchangeAt l i j p v (D.draw u t) ∈ Set.Icc (0:ℝ) 1 := hv t
  simp_rw [he, Measure.prod_prod, unitLaw_pass (hi' _), stopEvent_measure H.measurable δ p hi,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (fun x => x * ENNReal.ofReal (stopMass l δ p i j v))
    ((hD u).lintegral_comp hm)

theorem tailReport_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hi : i ≤ lastLevel d) (j : ℕ)
    (g : Pair d × ℝ → ℝ≥0∞) (x : Joint d (rows i) β) :
    (∫⁻ t, D.tailReport l δ i j g x t ∂tailLaw d μ) =
      exchangeMass ν (initialPotential l i j x.1) (l (center x.1 i j)) x.2.1 *
        stopped l δ i j g x := by
  rw [tailReport, lintegral_indicator_const (D.tailEvent_at H.measurable δ i j x.1 x.2.1)]
  by_cases hp : inside x.1
  · rw [tailEvent_measure hd H hξ hD hi j hp, stopped, ite_eq_left hp]
    ac_rfl
  · simp [tailEvent, hp, stopped]

end Source
end GaussianTilts.Local
