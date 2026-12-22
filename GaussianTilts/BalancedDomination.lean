module

public import GaussianTilts.BalancedIdealLaw
public import GaussianTilts.Additional

@[expose] public section

/-! The ideal likelihood dominates every contracted experiment in the
positive-part tests. Matching the column laws is sufficient, since the
reference columns are independent before changing the sign measure. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {d e n : ℕ} {l c : ℝ}

theorem likelihood_tail_upper (hc : 0 ≤ c) (ε : Word n) (l : ℝ) (x : E (2*n)) :
    max (likelihood ε l x - c) 0 ≤ count n :=
  max_le ((sub_le_self _ hc).trans (likelihood_le _ _ _)) (count_pos _).le

theorem variation_measurable (hn : 0 < n) (l c : ℝ) :
    Measurable (variation n l c) := by
  have h (ε : Word n) := (likelihood_lip hn ε l).continuous.measurable
  unfold variation
  simp only [Fintype.expect_eq_sum_div_card]
  fun_prop

theorem variation_nonneg (n : ℕ) (l c : ℝ) (x : E (2*n)) :
    0 ≤ variation n l c x := expect_nonneg fun _ _ => le_max_right _ _

theorem variation_le (hc : 0 ≤ c) (n : ℕ) (l : ℝ) (x : E (2*n)) :
    variation n l c x ≤ count n := by
  have h := expect_le_expect (s := univ) fun ε _ => likelihood_tail_upper hc ε l x
  rwa [Fintype.expect_const] at h

theorem variation_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hn : 0 < n) (l : ℝ) (hc : 0 ≤ c) {F : Ω → E (2*n)}
    (hF : Measurable F) : Integrable (fun u => variation n l c (F u)) μ :=
  (integrable_const (count n)).mono' ((variation_measurable hn _ _).comp hF).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (variation_nonneg _ _ _ _)]
      exact variation_le hc _ _ _)

theorem tail_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hn : 0 < n) (ε : Word n) (l : ℝ) (hc : 0 ≤ c)
    {F : Ω → E (2*n)} (hF : Measurable F) :
    Integrable (fun u => max (likelihood ε l (F u) - c) 0) μ := by
  have hh := (likelihood_lip hn ε l).continuous.measurable
  refine (integrable_const (count n)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun _ => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact likelihood_tail_upper hc _ _ _

theorem ideal_variation (hn : 0 < n) (ε : Word n) (l : ℝ) (hc : 0 ≤ c) :
    (∫ g, variation n l c g ∂stdGaussian (E (2*n))) =
      ∫ g, max (likelihood ε l g - c) 0 ∂stdGaussian (E (2*n)) := by
  have h := integral_uniform hn ε l (g := fun x => max (x-c) 0) (by fun_prop)
  unfold variation
  rw [integral_expect (fun δ => tail_integrable hn δ l hc (F := fun x => x) measurable_id)]
  exact h.symm

theorem responses_measurable {A : E e × E d → ℝ} (hA : Measurable A) :
    Measurable (fun z : E e × Columns d n => responses A z.1 z.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (2*n) => ℝ)).measurable.comp
    (Measurable.of_eval fun i => hA.comp (measurable_fst.prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin (2*n) => E d) i).measurable.comp measurable_snd)))

theorem fixed_responses {A : E e × E d → ℝ} (hA : Measurable A) (u : E e) :
    Measurable (responses (n := n) A u) :=
  (responses_measurable hA).comp (measurable_const.prodMk measurable_id)

theorem applyAll_measurable {f : ℝ → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (applyAll (m := m) f) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
    (Measurable.of_eval fun i => hf.comp (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).measurable)

theorem independent_laws (n : ℕ) {A : E e × E d → ℝ} (hA : Measurable A)
    (u : E e) {f : ℝ → ℝ} (hf : Measurable f)
    (hlaw : seedLaw.map f = (stdGaussian (E d)).map (fun w => A (u,w))) :
    (stdGaussian (Columns d n)).map (responses A u) =
      (stdGaussian (E (2*n))).map (applyAll f) := by
  let Q : (Fin (2*n) → ℝ) → E (2*n) := WithLp.toLp 2
  have hQ : Measurable Q := (PiLp.continuous_toLp 2 _).measurable
  let F := fun V : Fin (2*n) → E d => fun i => A (u,V i)
  let G := fun V : Fin (2*n) → ℝ => fun i => f (V i)
  have hF : Measurable F := Measurable.of_eval fun i => hA.comp
    (measurable_const.prodMk (measurable_pi_apply i))
  have hG : Measurable G := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hw : Measurable (fun w => A (u,w)) :=
    hA.comp (measurable_const.prodMk measurable_id)
  have hp : (Measure.pi (fun _ : Fin (2*n) => stdGaussian (E d))).map F =
      (Measure.pi (fun _ : Fin (2*n) => seedLaw)).map G := by
    unfold F G
    rw [Measure.pi_map_pi (fun _ => hw.aemeasurable), Measure.pi_map_pi
      (fun _ => hf.aemeasurable), hlaw]
  rw [← Local.stdGaussian_family,Measure.map_map (fixed_responses hA _)
    (PiLp.continuous_toLp 2 _).measurable, ← map_pi_eq_stdGaussian (ι := Fin (2*n)),
    Measure.map_map (applyAll_measurable hf _) (PiLp.continuous_toLp 2 _).measurable]
  change (Measure.pi (fun _ : Fin (2*n) => stdGaussian (E d))).map (Q ∘ F) =
    (Measure.pi (fun _ : Fin (2*n) => seedLaw)).map (Q ∘ G)
  rw [← Measure.map_map hQ hF, ← Measure.map_map hQ hG,hp]

theorem convex_comparison (rearrange : Ehrhard) (hn : 0 < n) (ε : Word n)
    {A : E e × E d → ℝ} (hA : Measurable A) (hL : ∀ u, LipschitzWith 1 (fun w => A (u,w)))
    (u : E e) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    (∫ V, variation n l c (responses A u V) ∂stdGaussian (Columns d n)) ≤
      ∫ g, max (likelihood ε l g - c) 0 ∂stdGaussian (E (2*n)) := by
  obtain ⟨f,hf,hfL,hlaw,_⟩ := rearrange _ _ 1 (hL u)
  have hfm := hfL.continuous.measurable
  have hμ := independent_laws n hA u hfm hlaw
  have hv := variation_measurable hn l c
  rw [← ideal_variation hn ε l hc,
    ← integral_map (fixed_responses hA u).aemeasurable hv.aestronglyMeasurable,
    hμ,integral_map (applyAll_measurable hfm _).aemeasurable hv.aestronglyMeasurable]
  exact integral_mono (variation_integrable hn l hc (applyAll_measurable hfm _))
    (variation_integrable hn l hc measurable_id) (fun x => variation_contract hf hfL hl x c)

end GaussianTilts.Paper.Balanced
