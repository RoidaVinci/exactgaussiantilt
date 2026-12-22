module
public import GaussianTilts.BalancedRare

@[expose] public section

/-! Under the reference law each potential gate compares a centered 1-Lipschitz statistic with the threshold. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
set_option maxHeartbeats 700000

section ColumnStatistic

variable {n : ℕ} {A : E d → ℝ}

def evaluateAll (n : ℕ) (A : E d → ℝ) (V : Columns d n) : E (2*n) :=
  WithLp.toLp 2 (fun i => A (V i))

theorem evaluated_lip (n : ℕ) (hA : LipschitzWith 1 A) :
    LipschitzWith 1 (evaluateAll n A) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using! hA.dist_le_mul (x i) (y i)

theorem column_law (j : Fin (2*n)) :
    MeasurePreserving (fun V : Columns d n => V j)
      (stdGaussian (Columns d n)) (stdGaussian (E d)) := by
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin (2*n) => E d) j).measurable
  refine ⟨hm, ?_⟩
  rw [← Local.stdGaussian_family,Measure.map_map hm (PiLp.continuous_toLp 2 _).measurable]
  exact (measurePreserving_eval (fun _ : Fin (2*n) => stdGaussian (E d)) j).map_eq

theorem eval_stat_mean (hA : LipschitzWith 1 A) (ε : Word n) :
    (∫ V, statistic ε (evaluateAll n A V) ∂stdGaussian (Columns d n)) = 0 := by
  have hi := lipschitz_integrable hA
  have hj (j : Fin (2*n)) :
      Integrable (fun V : Columns d n => A (V j)) (stdGaussian (Columns d n)) :=
    (column_law j).integrable_comp_of_integrable hi
  have he (j : Fin (2*n)) :
      (∫ V : Columns d n, A (V j) ∂stdGaussian (Columns d n)) = ∫ z, A z ∂stdGaussian (E d) := by
    rw [← integral_map (column_law j).measurable.aemeasurable
      hA.continuous.aestronglyMeasurable,(column_law j).map_eq]
  change (∫ V, ∑ j, weight ε j * A (V j) ∂stdGaussian (Columns d n)) = 0
  rw [integral_finsetSum _ (fun j _ => (hj j).const_mul (weight ε j))]
  simp only [integral_const_mul,he,← Finset.sum_mul,sum_weight,zero_mul]

theorem column_threshold (rearrange : Ehrhard) (hn : 0 < n) (hA : LipschitzWith 1 A)
    {g u : ℝ} (hg : excess g ≤ u) :
    (∫ V, 𝔼 ε : Word n, above u (statistic ε (evaluateAll n A V))
      ∂stdGaussian (Columns d n)) ≤ survival g := by
  have hl (ε : Word n) : LipschitzWith 1
      (fun V => statistic ε (evaluateAll n A V)) := by
    simpa using! (statistic_one hn ε).comp (evaluated_lip n hA)
  rw [integral_expect (fun ε => above_integrable (hl ε).continuous.measurable u)]
  have h (ε) : (∫ V, above u (statistic ε (evaluateAll n A V))
      ∂stdGaussian (Columns d n)) ≤ survival g := by
    refine le_trans (gaussian_excess rearrange (hl ε) ?_) (psi_le_survival hg)
    rw [eval_stat_mean hA,NNReal.coe_one]
    simp
  simpa only [Fintype.expect_const] using
    Finset.expect_le_expect (s := Finset.univ) fun ε _ => h ε

end ColumnStatistic

def gateTest (f : E d → ℝ) (i : ℕ) (x : Scene d) :=
  ENNReal.ofReal (above (threshold i) (testStat f x i))

theorem gateTest_eq (f : E d → ℝ) (i : ℕ) (x : Scene d) :
    gateTest f i x = if gate f x i then 1 else 0 := by
  unfold gateTest above gate
  split <;> simp

theorem gateTest_unit (f : E d → ℝ) (i : ℕ) (x : Scene d) : gateTest f i x ≤ 1 := by
  rw [gateTest_eq]
  split <;> simp

theorem gateTest_meas (hf : Measurable f) (i : ℕ) : Measurable (gateTest f i) :=
  ((above_measurable _).comp (stat_meas hf i)).ennreal_ofReal

theorem gate_reference (rearrange : Ehrhard) (hd : 0 < d) (hl : Lip 1 f)
    (i : ℕ) {g : ℝ} (hg : excess g ≤ threshold i) :
    (∫⁻ x, gateTest f i x ∂sceneLaw d) ≤ ENNReal.ofReal (survival g) := by
  let := forward_probability hd
  have hf := lip_one hl
  let W := fun (t : Forward d) (z : Pool d) (V : panel d i) (ε : Pattern i) =>
    above (threshold i) (statistic ε (raw f t.2 i z.1 V))
  have hi := above_integrable (μ := sceneLaw d) (stat_meas hf.continuous.measurable i)
    (threshold i)
  unfold gateTest
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
    (above_bounds _ _).1)]
  refine ENNReal.ofReal_le_ofReal (raw_const_le hd (i := i) (W := W) hi
    (fun t z V w ε => ?_) (fun _ _ _ _ => (above_bounds _ _).1) ?_)
  · rw [testStat,restored_entries]
    simp only [current,restored,patch_here,W]
  intro t z
  exact column_threshold rearrange (halfCount_pos fast i)
    (probe_lip hd hf fast i (precenter t.2 i z.1)) hg

end GaussianTilts.Paper.Balanced.Wrapper
