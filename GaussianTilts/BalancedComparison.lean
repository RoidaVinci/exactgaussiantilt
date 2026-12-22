module

public import GaussianTilts.BalancedPayment

@[expose] public section

/-! Balanced sign comparison, with all three classical premises
explicit in the final theorem. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {e d n : ℕ} {G A : E e × E d → ℝ} {D a : ℝ≥0} {ε : Word n} {l : ℝ}

theorem velocity_law (hn : 0 < n) (δ : Word n) :
    MeasurePreserving (velocity (d := d) δ)
      (stdGaussian (Columns d n)) (stdGaussian (E d)) :=
  Local.mix_law (weight_sq hn δ)

theorem exceed_measurable (hn : 0 < n) (h : jointLip D G) (v : ℝ) (δ : Word n) :
    Measurable (exceed n G v δ) :=
  (above_measurable v).comp ((joint_measurable h).comp
    (measurable_fst.prodMk ((velocity_law hn δ).measurable.comp measurable_snd)))

theorem ordinary_exceed (hn : 0 < n) (Q : Family G a) (v : ℝ) (u : E e) :
    ordinaryAt (exceed n G v) u = ∫ z, above v ((Q u).q z) ∂seedLaw := by
  have he (δ : Word n) : (∫ V, exceed n G v δ (u,V) ∂stdGaussian (Columns d n)) =
      ∫ z, above v ((Q u).q z) ∂seedLaw := by
    have hp := velocity_law (d := d) hn δ
    have hb : Measurable (fun w => above v (G (u,w))) :=
      (above_measurable _).comp (Q u).regular.continuous.measurable
    rw [(Q u).integral_eq (above_measurable _),← hp.map_eq,
      integral_map hp.measurable.aemeasurable hb.aestronglyMeasurable]
    rfl
  unfold ordinaryAt
  simp_rw [he]
  exact Fintype.expect_const _

theorem exceed_at (rearrange : Ehrhard) (hn : 0 < n) (hA : Measurable A)
    (hL : ∀ u, LipschitzWith 1 (fun w => A (u,w))) (hl : 0 ≤ l)
    (h : jointLip D G) (Q : Family G a) (p : Profile ε l) (v : ℝ) (u : E e) :
    weightedAt A l (exceed n G v) u ≤ ∫ z, above v ((Q u).q (p.T z)) ∂seedLaw := by
  obtain ⟨c,hc,he⟩ := p.attained hn (Q u).mono v
  rw [← he,← ordinary_exceed hn Q]
  exact test_price_at rearrange hn hA hL hl (exceed_measurable hn h v)
    (fun _ _ => above_bounds _ _) p u hc

theorem exceed_comparison (rearrange : Ehrhard) (ls : Gross) (hn : 0 < n)
    (hA : Measurable A) (hL : ∀ u, LipschitzWith 1 (fun w => A (u,w))) (hl : 0 ≤ l)
    (hD : 0 < D) (h : jointLip D G) (Q : Family G a) (p : Profile ε l) (v : ℝ) :
    biased A l (exceed n G v) ≤
      psi ((v - (∫ u, (∫ w, G (u,w) ∂stdGaussian (E d)) ∂stdGaussian (E e)) -
        a * drift n l) / D) := by
  have hB := warped_regular rearrange h Q p.lip
  have hi := paired_integrable (B := fun x => above v (warped Q p.T x))
    ((above_measurable v).comp hB.continuous.measurable)
    (above_integrable hB.continuous.measurable v)
  refine le_trans ?_ (warped_tail rearrange ls hn hl hD h Q p v)
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall
    (weighted_nonneg (F := exceed n G v) A l (fun _ _ => above_bounds _ _)))
    hi.integral_prod_left
    (Filter.Eventually.of_forall (exceed_at rearrange hn hA hL hl h Q p v))

theorem theorem21 (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross) : Comparison := by
  intro d e n hn A hA hL l hl
  obtain ⟨ε⟩ := (inferInstance : Nonempty (Word n))
  obtain ⟨p⟩ := profile_exists rearrange contract hn ε l
  constructor
  · intro G D a hD h hg v
    obtain ⟨Q⟩ := family_exists rearrange hg
    exact exceed_comparison rearrange ls hn hA hL hl hD h Q p v
  · intro F hF hb g hg
    exact gate_comparison rearrange ls hn hA hL hl p hF hb hg

end GaussianTilts.Paper.Balanced
