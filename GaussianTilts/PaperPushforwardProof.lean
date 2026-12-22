module

public import GaussianTilts.Statements
public import GaussianTilts.PaperResultsProof
public import GaussianTilts.Bridge

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

variable {d : ℕ} {Y : Type} [MeasurableSpace Y] {G : E d → Y} {R : Y → ℝ}

namespace Algorithm

/-- Generate one point for the next query or for the final report. -/
def through (P : Algorithm (E d) (E d)) (G : E d → Y) (hG : Measurable G) :
    Algorithm Y Y where
  Ω := P.Ω
  μ := P.μ
  action n t := Sum.map G G (P.action n t)
  valid n := (hG.sumMap hG).comp (P.valid n)

theorem through_range (P : Algorithm (E d) (E d)) (hG : Measurable G)
    (n : ℕ) (t : P.Ω × (Fin n → ℝ)) :
    ∃ z, (P.through G hG).action n t = .inl (G z) ∨
      (P.through G hG).action n t = .inr (G z) := by
  cases h : P.action n t with
  | inl z => exact ⟨z,Or.inl (by simp [through,h])⟩
  | inr z => exact ⟨z,Or.inr (by simp [through,h])⟩

/-- The charged count is identical on each terminating tape. The query
list is obtained by applying G once to each latent query. -/
theorem EndsAt.through {P : Algorithm (E d) (E d)} (hG : Measurable G)
    {t : P.Ω} {z : E d} {n : ℕ} (h : P.EndsAt (R ∘ G) t z n) :
    (P.through G hG).EndsAt R t (G z) n := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨G ∘ x,fun i => congrArg (Sum.map G G) (hx i),congrArg (Sum.map G G) hy⟩

theorem Solves.through {P : Algorithm (E d) (E d)} (hG : Measurable G) (hR : Measurable R)
    {B ξ r : ℝ} {b : ℝ≥0∞} (hf : Observed B ξ (R ∘ G))
    (h : P.Solves (R ∘ G) r b (Exact (R ∘ G))) :
    (P.through G hG).Solves R r b (fun law => law = rewardTilt ((stdGaussian (E d)).map G) R) := by
  obtain ⟨y,N,hy,hN,ht,he,hc⟩ := h
  refine ⟨G ∘ y,N,hG.comp hy,hN,ht.mono (fun _ hh => hh.through hG),?_,hc⟩
  have ho := observed_iff.mp hf
  have := ho.probability
  have hm : P.μ.map y = target (R ∘ G) := by
    refine Measure.ext fun s hs => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)).mp ?_
    exact (he s hs).trans (target_exact ho s hs).symm
  change P.μ.map (G ∘ y) = _
  rw [← Measure.map_map hG hy,hm]
  exact push_tilt (gaussian d) hG hR

end Algorithm

/-- Reward tilting with a known generator, including Gaussian maps
of deficient rank. The public parameter L bounds the latent Lipschitz
constant up to the uniform perturbation allowed by Theorem 5. -/
theorem pushforward : PushforwardClaim := by
  intro r hr
  obtain ⟨c,D,hc,hD,h⟩ := theorem2 r hr
  refine ⟨c,D,hc,hD,?_⟩
  intro d L hL Y mY G hG
  let ξ := c / ((1+(d:ℝ))^3 * (1+L^2)^6)
  obtain ⟨P,hP⟩ := h d (L^2) ξ (sq_nonneg _) (by unfold ξ; positivity) le_rfl
  refine ⟨P.through G hG,P.through_range hG,?_⟩
  intro R hR hf
  obtain ⟨hz,hs⟩ := hP _ hf
  have hi := (observed_iff.mp hf).integrable_exp
  refine ⟨(integrable_map_measure hR.exp.aestronglyMeasurable hG.aemeasurable).mpr hi,?_,?_⟩
  · rw [integral_map hG.aemeasurable hR.exp.aestronglyMeasurable]
    exact hz
  · rw [Real.sqrt_sq hL] at hs
    exact hs.through hG hR hf

end GaussianTilts.Paper
