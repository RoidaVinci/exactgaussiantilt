module

public import GaussianTilts.Minimax
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

section Grid

variable {d : ℕ} {a L B η r c D : ℝ}

/-- Integer grid indices, with one fixed shift per coordinate. -/
def gridIndex (a : ℝ) (u : Fin d → ℝ) (x : Space d) : Fin d → ℤ :=
  fun i => ⌊x i / a + u i⌋

def gridPoint (a : ℝ) (k : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i => a * (k i : ℝ))

def gridBudget (d : ℕ) (L a η : ℝ) := η + L*a*Real.sqrt d

theorem gridIndex_measurable (a : ℝ) (u : Fin d → ℝ) : Measurable (gridIndex a u) := by
  refine Measurable.of_eval fun i => ?_
  exact Int.measurable_floor.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.div_const a).add_const (u i))

theorem grid_reply_measurable (a : ℝ) (u : Fin d → ℝ) (reply : (Fin d → ℤ) → ℝ) :
    Measurable (reply ∘ gridIndex a u) :=
  (measurable_of_countable reply).comp (gridIndex_measurable _ _)

theorem grid_coordinate (ha : 0 < a) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |a * (⌊x/a + u⌋ : ℝ) - x| ≤ a := by
  have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le (x / a + u)) ha.le
  have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / a + u)) ha
  rw [mul_add, mul_div_cancel₀ _ ha.ne'] at h₁ h₂
  apply abs_le.mpr
  constructor
  · linarith [mul_nonneg ha.le hu.1]
  · linarith [mul_le_mul_of_nonneg_left hu.2 ha.le]

theorem grid_distance (ha : 0 < a) {u : Fin d → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (x : Space d) :
    dist (gridPoint a (gridIndex a u x)) x ≤ a * Real.sqrt d := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_card_nsmul _ _ (a^2) ?_)).trans ?_
  · intro i _
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      simpa [Real.norm_eq_abs, gridPoint, gridIndex] using grid_coordinate ha (hu i) (x i)) 2
  · simp [nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d : (0:ℝ) ≤ d), Real.sqrt_sq ha.le, mul_comm]

theorem grid_error (ha : 0 < a) (hL : 0 ≤ L)
    {u : Fin d → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    {f : Space d → ℝ} (hf : IsInput L f) {reply : (Fin d → ℤ) → ℝ}
    (he : ∀ k, |reply k - f (gridPoint a k)| ≤ η) (x : Space d) :
    |(reply ∘ gridIndex a u) x - f x| ≤ gridBudget d L a η := by
  have hdist := LipschitzWith.dist_le_mul hf (gridPoint a (gridIndex a u x)) x
  rw [Real.dist_eq, Real.coe_toNNReal L hL] at hdist
  refine (abs_sub_le _ (f (gridPoint a (gridIndex a u x))) _).trans
    (add_le_add (he _) (hdist.trans ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (grid_distance ha hu x) hL

/-- The analytic part of Corollary 15 holds for every shift, any grid spacing,
and every common measurable output map. -/
theorem grid_tv {Y : Type*} [MeasurableSpace Y] (ha : 0 < a) (hL : 0 ≤ L) (hη : 0 ≤ η)
    {u : Fin d → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    {f : Space d → ℝ} (hf : IsInput L f) {reply : (Fin d → ℤ) → ℝ}
    (he : ∀ k, |reply k - f (gridPoint a k)| ≤ η)
    {rounding : Space d → Y} (hround : Measurable rounding) :
    TVLe ((target (reply ∘ gridIndex a u)).map rounding) ((target f).map rounding)
      (Real.exp (2 * gridBudget d L a η) - 1) := by
  have hobs : IsObserved (L^2) (gridBudget d L a η) (reply ∘ gridIndex a u) :=
    ⟨grid_reply_measurable _ _ _, f, by rwa [Real.sqrt_sq hL], grid_error ha hL hu hf he⟩
  exact (tv_tilted_of_close hobs.integrable_exp hf.integrable_exp (grid_error ha hL hu hf he)
    (by unfold gridBudget; positivity)).map hround

/-- Query, termination and accuracy guarantees of Corollary 15 from Theorem 5.
The sampler is selected before the ideal function and the reply table. -/
theorem rounded_sampler_of_robust {Y : Type*} [MeasurableSpace Y]
    (hR : RobustBound r c D) (ha : 0 < a) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hB : L^2 ≤ B) (hb : gridBudget d L a η ≤ tolerance d B c)
    {u : Fin d → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    {rounding : Space d → Y} (hround : Measurable rounding) :
    ∃ P : Sampler d, ∀ f : Space d → ℝ, IsInput L f → ∀ reply : (Fin d → ℤ) → ℝ,
      (∀ k, |reply k - f (gridPoint a k)| ≤ η) →
      let g := reply ∘ gridIndex a u
      (∀ᵐ t ∂seedLaw, P.Terminates g t) ∧
      P.cost r g ≤ ENNReal.ofReal (D * scale B) ∧
      TVLe (seedLaw.map (rounding ∘ P.out g)) ((target f).map rounding)
        (Real.exp (2 * gridBudget d L a η) - 1) := by
  obtain ⟨P,hP⟩ := hR d B _ ((sq_nonneg _).trans hB) (by unfold gridBudget; positivity) hb
  refine ⟨P, fun f hf reply he => ?_⟩
  have hm := grid_reply_measurable a u reply
  have hobs : IsObserved B (gridBudget d L a η) (reply ∘ gridIndex a u) :=
    ⟨hm, f, hf.mono ((le_abs_self _).trans (Real.abs_le_sqrt hB)), grid_error ha hL hu hf he⟩
  obtain ⟨ht,hmap,hcost⟩ := hP _ hobs
  refine ⟨ht,hcost,?_⟩
  rw [← Measure.map_map hround (P.out_measurable hm), hmap]
  exact grid_tv ha hL hη hu hf he hround

theorem error_at_most {b ε : ℝ} (hε : 0 ≤ ε) (hb : b ≤ Real.log (1+ε) / 2) :
    Real.exp (2*b) - 1 ≤ ε := by
  rw [sub_le_iff_le_add, add_comm ε, ← Real.le_log_iff_exp_le (by positivity)]
  linarith

end Grid
end GaussianTilts
