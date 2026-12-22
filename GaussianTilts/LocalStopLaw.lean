module

public import GaussianTilts.LocalStops

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Distribution of the deterministic first-stop function on the test tape. -/

variable {d i j n : ℕ} {β : Type*} {δ : ℝ} {l : Space d → β → ℝ}
  {Ω : Type*} [MeasurableSpace Ω]

theorem indexed {Y : Type*} [MeasurableSpace Y] {j : Ω → ℕ} {f : ℕ → Ω → Y}
    (hj : Measurable j) (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x => f (j x) x) := by
  have hm : Measurable (fun w : Ω × ℕ => f w.2 w.1) :=
    measurable_from_prod_countable_left hf
  exact hm.comp (f := fun x => (x,j x)) (measurable_id.prodMk hj)

theorem indexedSet {j : Ω → ℕ} {f : ℕ → Ω → Prop}
    (hj : Measurable j) (hf : ∀ k, MeasurableSet {x | f k x}) :
    MeasurableSet {x | f (j x) x} :=
  measurableSet_setOfPred.mpr (indexed hj (fun k => measurableSet_setOfPred.mp (hf k)))

theorem stop_expand {M : Type*} [AddCommMonoid M] (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d)
    (j : ℕ) (v : β) (a : Tests d) (f : ℕ → M) :
    f (firstStop l δ p (lastLevel d) j v a) =
      ∑ i ∈ Finset.range (lastLevel d+1),
        (stopEvent l δ p i (pathIndex (lastLevel d) j i) v).indicator (fun _ => f i) a := by
  classical
  let k := firstStop l δ p (lastLevel d) j v a
  have hk : k ∈ Finset.range (lastLevel d + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (firstStop_le _ _ _ _ _ _ _))
  calc
    _ = ∑ i ∈ Finset.range (lastLevel d+1), if k = i then f i else 0 := by
      rw [Finset.sum_ite_eq, ite_eq_left hk]
    _ = _ := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have he := firstStop_path l δ p (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j v a
      rw [Set.indicator_apply, ← he]
      by_cases hk : k = i
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk]

variable [MeasurableSpace β]

theorem firstStop_measurable_at (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (n j : ℕ) {p : Ω → Pair d} {v : Ω → β} {a : Ω → Tests d}
    (hp : Measurable p) (hv : Measurable v) (ha : Measurable a) :
    Measurable (fun x => firstStop l δ (p x) n j (v x) (a x)) := by
  have hm (k : ℕ) : MeasurableSet {x |
      testAt (a x) k ∈ passEvent l δ (p x) k (pathIndex n j k) (v x)} :=
    passEvent_measurable hl δ k _ hp hv ((testAt_measurable d k).comp ha)
  have he (i : ℕ) : MeasurableSet {x | firstStop l δ (p x) n j (v x) (a x) = i} := by
    simp only [firstStop_eq, Set.ofPred_and, Set.ofPred_forall]
    exact (hm i).compl.inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => hm k)
  exact measurable_to_countable fun _ => he _

theorem firstStop_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (n : ℕ) {p : Ω → Pair d} {j : Ω → ℕ} {v : Ω → β} {a : Ω → Tests d}
    (hp : Measurable p) (hj : Measurable j) (hv : Measurable v) (ha : Measurable a) :
    Measurable (fun x => firstStop l δ (p x) n (j x) (v x) (a x)) :=
  indexed (f := fun k x => firstStop l δ (p x) n k (v x) (a x)) hj
    (fun k => firstStop_measurable_at hl δ n k hp hv ha)

theorem stopEvent_measurable (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) : MeasurableSet (stopEvent l δ p i j v) :=
  (firstStop_measurable_at hl δ i j (p := fun _ => p) (v := fun _ => v)
    measurable_const measurable_const measurable_id) (measurableSet_singleton i)

theorem stopEvent_measure (hl : Measurable (Function.uncurry l)) (δ : ℝ) (p : Pair d)
    (hi : i ≤ lastLevel d) (j : ℕ) (v : β) :
    (testsLaw d) (stopEvent l δ p i j v) = ENNReal.ofReal (stopMass l δ p i j v) := by
  rw [← stopEvent_real hl δ p hi j v, ofReal_measureReal]

theorem firstStop_integral (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (j : ℕ) (v : β) (f : ℕ → ℝ) :
    (∫ a, f (firstStop l δ p (lastLevel d) j v a) ∂testsLaw d) =
      ∑ i ∈ Finset.range (lastLevel d+1),
        stopMass l δ p i (pathIndex (lastLevel d) j i) v * f i := by
  simp_rw [stop_expand l δ p j v _ f]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator
    (stopEvent_measurable hl δ p i _ v))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [integral_indicator_const _ (stopEvent_measurable hl _ _ _ _ _),
    stopEvent_real hl _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), smul_eq_mul]

theorem firstStop_lintegral (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (j : ℕ) (v : β) (f : ℕ → ℝ≥0∞) :
    (∫⁻ a, f (firstStop l δ p (lastLevel d) j v a) ∂testsLaw d) =
      ∑ i ∈ Finset.range (lastLevel d+1),
        ENNReal.ofReal (stopMass l δ p i (pathIndex (lastLevel d) j i) v) * f i := by
  simp_rw [stop_expand l δ p j v _ f]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator
    (stopEvent_measurable hl δ p i _ v))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [lintegral_indicator_const (stopEvent_measurable hl _ _ _ _ _),
    stopEvent_measure hl _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_comm]

end GaussianTilts.Local
