module

public import GaussianTilts.LocalStopLaw
public import GaussianTilts.LocalLogTree

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The actual score function on independent test and fresh tapes.
A finite dimension-dependent bound on absolute log is used only to justify
Fubini. The subsequent lower bound is uniform in dimension. -/

variable {d i j : ℕ} {β : Type*} {δ : ℝ} {l : Space d → β → ℝ}

def sheetScore (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β)
    (b : Sheets d) := arcScore l δ p i j v (sheetAt b i).1 (sheetAt b i).2

def selectedScore (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (j : ℕ) (v : β)
    (a : Tests d) (b : Sheets d) :=
  let i := firstStop l δ p (lastLevel d) j v a
  sheetScore l δ p i (pathIndex (lastLevel d) j i) v b

def logBox (d : ℕ) := ∑ i ∈ Finset.range (lastLevel d+1),
  (|Real.log (coeff i)| + |Real.log (coeff i*(1+2^(rows i)))|)

def freshAverage (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ)
    (v : β) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ ε, ∫⁻ G, f (arcScore l δ p i j v ε G) ∂columnLaw d (rows i) ∂fair (rows i)

theorem selectedScore_pos (l : Space d → β → ℝ) (δ : ℝ)
    (p : Pair d) (j : ℕ) (v : β) (a : Tests d) (b : Sheets d) :
    0 < selectedScore l δ p j v a b := arcScore_pos _ _ _ _ _ _ _ _

theorem logBox_nonneg (d : ℕ) : 0 ≤ logBox d := Finset.sum_nonneg fun _ _ => by positivity

theorem arcLog_bound (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d)
    (hi : i ≤ lastLevel d) (j : ℕ) (v : β) (ε : Signs (rows i)) (G : MatrixSample d (rows i)) :
    |Real.log (arcScore l δ p i j v ε G)| ≤ logBox d := by
  have hm : Real.log (coeff i) ≤ Real.log (arcScore l δ p i j v ε G) ∧
      Real.log (arcScore l δ p i j v ε G) ≤ Real.log (coeff i*(1+2^(rows i))) :=
    log_score_bounds (coeff_pos i) _ _
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => |Real.log (coeff i)| +
    |Real.log (coeff i*(1+2^(rows i)))|) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log (coeff i)), abs_nonneg (Real.log (coeff i*(1+2^(rows i))))]
  · linarith [le_abs_self (Real.log (coeff i*(1+2^(rows i)))), abs_nonneg (Real.log (coeff i))]

theorem selectedLog_bound (l : Space d → β → ℝ) (δ : ℝ)
    (p : Pair d) (j : ℕ) (v : β) (a : Tests d) (b : Sheets d) :
    |Real.log (selectedScore l δ p j v a b)| ≤ logBox d :=
  arcLog_bound _ _ _ (firstStop_le _ _ _ _ _ _ _) _ _ _ _

variable [MeasurableSpace β] {Ω : Type*} [MeasurableSpace Ω]

theorem sheetScore_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) {p : Ω → Pair d} {v : Ω → β} {b : Ω → Sheets d}
    (hp : Measurable p) (hv : Measurable v) (hb : Measurable b) :
    Measurable (fun x => sheetScore l δ (p x) i j (v x) (b x)) :=
  arcScore_measurable hl δ i j hp hv ((sheetAt_measurable d i).comp hb).fst
    ((sheetAt_measurable d i).comp hb).snd

theorem selectedScore_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    {p : Ω → Pair d} {j : Ω → ℕ} {v : Ω → β} {a : Ω → Tests d} {b : Ω → Sheets d}
    (hp : Measurable p) (hj : Measurable j) (hv : Measurable v)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => selectedScore l δ (p x) (j x) (v x) (a x) (b x)) := by
  refine indexed (f := fun i x => sheetScore l δ (p x) i (pathIndex (lastLevel d) (j x) i)
    (v x) (b x)) (firstStop_measurable hl δ (lastLevel d) hp hj hv ha) (fun i => ?_)
  exact indexed (f := fun k x => sheetScore l δ (p x) i (pathIndex (lastLevel d) k i)
    (v x) (b x)) hj (fun k => sheetScore_measurable hl δ i _ hp hv hb)

theorem selectedLog_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    {p : Ω → Pair d} {j : Ω → ℕ} {v : Ω → β} {a : Ω → Tests d} {b : Ω → Sheets d}
    (hp : Measurable p) (hj : Measurable j) (hv : Measurable v)
    (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun x => Real.log (selectedScore l δ (p x) (j x) (v x) (a x) (b x))) μ := by
  refine Integrable.of_bound (selectedScore_measurable hl δ hp hj hv ha hb).log.aestronglyMeasurable
    (logBox d) (Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs]
  exact selectedLog_bound _ _ _ _ _ _ _

theorem freshAverage_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) {p : Ω → Pair d} {v : Ω → β} {f : Ω × ℝ → ℝ≥0∞}
    (hp : Measurable p) (hv : Measurable v) (hf : Measurable f) :
    Measurable (fun x => freshAverage l δ (p x) i j (v x) (fun s => f (x,s))) := by
  have hm : Measurable (fun q : (Ω × Signs (rows i)) × MatrixSample d (rows i) =>
      f (q.1.1, arcScore l δ (p q.1.1) i j (v q.1.1) q.1.2 q.2)) :=
    hf.comp (measurable_fst.fst.prodMk (arcScore_measurable hl δ i j
      (hp.comp measurable_fst.fst) (hv.comp measurable_fst.fst) measurable_fst.snd measurable_snd))
  exact hm.lintegral_prod_right'.lintegral_prod_right'

theorem sheetScore_lintegral (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (p : Pair d) (hi : i ≤ lastLevel d) (j : ℕ) (v : β) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, f (sheetScore l δ p i j v b) ∂sheetsLaw d) = freshAverage l δ p i j v f := by
  have hm : Measurable (fun x : Fresh d i => f (arcScore l δ p i j v x.1 x.2)) :=
    hf.comp (arcScore_measurable hl δ i j measurable_const measurable_const
      measurable_fst measurable_snd)
  exact ((sheetAt_law hi).lintegral_comp hm).trans (lintegral_prod _ hm.aemeasurable)

theorem sheetLog_integral (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (p : Pair d) (hi : i ≤ lastLevel d) (j : ℕ) (v : β) :
    (∫ b, Real.log (sheetScore l δ p i j v b) ∂sheetsLaw d) = freshLog l δ p i j v := by
  let g := fun x : Fresh d i => Real.log (arcScore l δ p i j v x.1 x.2)
  have hm : Measurable g := (arcScore_measurable hl δ i j measurable_const measurable_const
    measurable_fst measurable_snd).log
  have hI : Integrable g (freshLaw d i) := Integrable.of_bound hm.aestronglyMeasurable (logBox d)
    (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact arcLog_bound _ _ _ hi _ _ _ _))
  have he := (sheetAt_law hi).map_eq
  have h := integral_map (μ := sheetsLaw d) (sheetAt_law hi).measurable.aemeasurable
    (f := g) hm.aestronglyMeasurable
  rw [he] at h
  exact h.symm.trans (integral_prod g hI)

theorem selectedScore_lintegral (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (p : Pair d) (j : ℕ) (v : β) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, ∫⁻ b, f (selectedScore l δ p j v a b) ∂sheetsLaw d ∂testsLaw d) =
      ∑ i ∈ Finset.range (lastLevel d+1),
        ENNReal.ofReal (stopMass l δ p i (pathIndex (lastLevel d) j i) v) *
        freshAverage l δ p i (pathIndex (lastLevel d) j i) v f := by
  refine (firstStop_lintegral hl δ p j v (fun i =>
    ∫⁻ b, f (sheetScore l δ p i (pathIndex (lastLevel d) j i) v b) ∂sheetsLaw d)).trans ?_
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [sheetScore_lintegral hl δ p (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _ _ hf]

theorem selectedLog_integral (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (p : Pair d) (j : ℕ) (v : β) :
    (∫ a, ∫ b, Real.log (selectedScore l δ p j v a b) ∂sheetsLaw d ∂testsLaw d) =
      ∑ i ∈ Finset.range (lastLevel d+1), stopLog l δ p i (pathIndex (lastLevel d) j i) v := by
  refine (firstStop_integral hl δ p j v (fun i =>
    ∫ b, Real.log (sheetScore l δ p i (pathIndex (lastLevel d) j i) v b) ∂sheetsLaw d)).trans ?_
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [sheetLog_integral hl δ p (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), stopLog]

end GaussianTilts.Local
