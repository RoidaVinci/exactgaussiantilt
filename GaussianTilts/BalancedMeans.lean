module

public import GaussianTilts.BalancedLinear
public import GaussianTilts.BalancedHilbert

@[expose] public section

/-! Mean of the projected column experiment. The rows are generally dependent.
Only the one-row marginals are used here. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n d : ℕ} {A : E d → ℝ}

theorem projection_lip {m : ℕ} (i : Fin m) :
    LipschitzWith 1 (fun x : E m => x i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  exact PiLp.norm_apply_le (x-y) i

theorem integrable_observation (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (i : Fin (2*n)) :
    Integrable (fun G => observations A ε w G i) (stdGaussian (Columns d n)) :=
  lipschitz_integrable ((projection_lip i).comp (observations_lip hn hA ε w))

theorem observation_row (hn : 0 < n) (ε : Word n) (w : E d)
    (G : Columns d n) (i : Fin (2*n)) :
    projected ε w G i =
      weight ε i • (w + √((↑(2*n:ℕ) : ℝ)-1) • Local.mix (Local.rowWeight (signs ε) i) G) := by
  change Local.reconstruct (weight ε) G w i = _
  rw [weight_mode, ← Local.scaled_row (by omega : 1 < 2*n), smul_smul, mul_comm (Local.mode _ _),
    Local.mode_cancel, one_smul]

theorem observation_mean (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (i : Fin (2*n)) :
    (∫ G, observations A ε w G i ∂stdGaussian (Columns d n)) = slotMean n A w (bit ε i) := by
  have hp : MeasurePreserving (Local.mix (Local.rowWeight (signs ε) i))
      (stdGaussian (Columns d n)) (stdGaussian (E d)) := Local.rowWeight_law (d := d) (by omega : 1 < 2*n) (signs ε) i
  have hm := hA.continuous
  unfold slotMean
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by apply Continuous.aestronglyMeasurable; fun_prop)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun G =>
    congrArg A (observation_row hn ε w G i))

def offset (n : ℕ) (A : E d → ℝ) (w : E d) :=
  (slotMean n A w 1 + slotMean n A w (-1))/2

theorem mean_affine (hn : 0 < n) (hA : LipschitzWith 1 A)
    (ε : Word n) (w : E d) (i : Fin (2*n)) :
    (∫ G, observations A ε w G i ∂stdGaussian (Columns d n)) =
      offset n A w + weight ε i * slope n A w := by
  rw [observation_mean hn hA, offset, weight, slope]
  have hs : 0 < √(↑(2*n:ℕ) : ℝ) := by positivity
  rcases bit_mem ε i with h|h <;> rw [h] <;> field_simp <;> ring

theorem stat_lip (hn : 0 < n) (hA : LipschitzWith 1 A) (ε δ : Word n) (w : E d) :
    LipschitzWith 1 (fun G => statistic δ (observations A ε w G)) := by
  simpa only [one_mul] using! (statistic_one hn δ).comp (observations_lip hn hA ε w)

theorem stat_mean (hn : 0 < n) (hA : LipschitzWith 1 A) (ε δ : Word n) (w : E d) :
    (∫ G, statistic δ (observations A ε w G) ∂stdGaussian (Columns d n)) =
      corr ε δ * slope n A w := by
  unfold statistic
  rw [integral_finsetSum _ (fun i _ => (integrable_observation hn hA ε w i).const_mul (weight δ i))]
  simp_rw [integral_const_mul, mean_affine hn hA ε w, mul_add, ← mul_assoc,
    mul_comm (weight δ _) (weight ε _)]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_weight, weight_dot, zero_mul, zero_add]

theorem stat_centred (hn : 0 < n) (hA : LipschitzWith 1 A) (ε : Word n) (w : E d) :
    (∫ G, statistic ε (observations A ε w G) ∂stdGaussian (Columns d n)) =
      slope n A w := by
  rw [stat_mean hn hA, ← weight_dot]
  simp_rw [← sq, weight_sq hn, one_mul]

end GaussianTilts.Paper.Balanced
