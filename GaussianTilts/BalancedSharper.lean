module

public import GaussianTilts.Additional
public import GaussianTilts.BalancedCorrection

@[expose] public section

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {d n : ℕ} {A : E d → ℝ}

theorem integral_observations (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (i : Fin (2*n)) :
    (∫ G, observations A ε w G ∂stdGaussian (Columns d n)) i =
      offset n A w + weight ε i * slope n A w := by
  have h := observations_lip hn hA ε w
  have hi := (integrable_norm_iff h.continuous.aestronglyMeasurable).mp
    (lipschitz_integrable h.norm)
  let P : E (2*n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (2*n) => ℝ) i
  exact (P.integral_comp_comm hi).symm.trans (mean_affine hn hA ε w i)

theorem normalizer_ideal (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (l : ℝ) (g : E (2*n)) :
    normalizer n l ((∫ G, observations A ε w G ∂stdGaussian (Columns d n)) + g) =
      normalizer n l (shifted ε (slope n A w) g) := by
  rw [show ((∫ G, observations A ε w G ∂stdGaussian (Columns d n)) + g) =
      WithLp.toLp 2 (fun i => offset n A w + shifted ε (slope n A w) g i) by
    ext i
    rw [PiLp.add_apply,integral_observations hn hA]
    change _ = offset n A w + (g i + weight ε i * slope n A w)
    ring]
  exact normalizer_shift _ _ _ _

/-- The only imported comparison is for general Lipschitz maps and convex
tests. The projection, offset cancellation and balance correction are proved here. -/
theorem lemma23 (comparison : Pinelis) : SharperSign := by
  intro d n hn A hA ε w l _
  refine ⟨ideal_concave hn ε l,ideal_lower hn ε l,?_⟩
  have h := comparison (Columns d n) (E (2*n)) (observations A ε w)
    (fun x => log (normalizer n l x)) _ (observations_lip hn hA ε w)
    (log_normalizer_convex n l) (log_normalizer_lip hn l)
  simp_rw [normalizer_ideal hn hA] at h
  rw [ideal,log_likelihood_integral hn hA]
  exact sub_le_sub_left h _

end GaussianTilts.Paper.Balanced
