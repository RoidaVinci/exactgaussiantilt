module

public import GaussianTilts.TransportExtensionCutoff

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! Energy convergence for the graph cutoff. The outer scalar radius
cancels the inverse radius in the derivative of the graph. -/

variable {d : ℕ} {g : Space d → ℝ} {x : Space d} {μ : Measure (Space d)} {n : ℕ}

namespace Cutoff

theorem graph_derivative (hg : ContDiff ℝ 1 g) (x : Space d) :
    ‖fderiv ℝ (graph g) x‖ ≤ 1 + ‖fderiv ℝ g x‖ := by
  have he : fderiv ℝ (graph g) x = (ContinuousLinearMap.id ℝ (Space d)).prod (fderiv ℝ g x) :=
    ((hasFDerivAt_id x).prodMk ((hg.differentiable one_ne_zero x).hasFDerivAt)).fderiv
  rw [he]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,Prod.norm_mk,
    add_mul,one_mul]
  exact max_le (le_add_of_nonneg_right (by positivity)) (((fderiv ℝ g x).le_opNorm v).trans
    (le_add_of_nonneg_left (norm_nonneg _)))

theorem trim_derivative (hg : ContDiff ℝ 1 g) {K : ℝ} (hk : 0 ≤ K)
    (hK : ∀ z : Space d × ℝ, ‖fderiv ℝ probe z‖ ≤ K) (n : ℕ) (x : Space d) :
    ‖fderiv ℝ (trim n g) x‖ ≤ K * (1 + ‖fderiv ℝ g x‖) := by
  have hn := radius_pos n
  have hd := (graph_smooth hg).differentiable one_ne_zero x
  have hi := hd.const_smul (radius n)⁻¹
  have ho := probe_smooth.differentiable one_ne_zero (((radius n)⁻¹ • graph g) x)
  rw [trim,fderiv_const_smul (ho.comp x hi),norm_smul,Real.norm_eq_abs,abs_of_pos hn,
    fderiv_comp x ho hi, fderiv_const_smul hd]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hn.le).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
  refine le_trans (b := radius n * (K * ((radius n)⁻¹ * (1 + ‖fderiv ℝ g x‖)))) ?_ (by field_simp; exact le_rfl)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hK _) (mul_le_mul_of_nonneg_left
    (graph_derivative hg x) (by positivity)) (by positivity) hk) hn.le

theorem trim_energy (hg : ContDiff ℝ 1 g) {K : ℝ} (hk : 0 ≤ K)
    (hK : ∀ z : Space d × ℝ, ‖fderiv ℝ probe z‖ ≤ K) (n : ℕ) (x : Space d) :
    ‖energy (trim n g) x‖ ≤ (2*K^2) * (1 + energy g x) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _ _),energy,energy]
  refine (pow_le_pow_left₀ (norm_nonneg _) (trim_derivative hg hk hK n x) 2).trans ?_
  rw [mul_pow,mul_assoc, mul_left_comm (2:ℝ) (K^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
  nlinarith [sq_nonneg (1-‖fderiv ℝ g x‖)]

theorem energy_tendsto [IsFiniteMeasure μ] (hg : ContDiff ℝ 1 g)
    (hi : Integrable (energy g) μ) :
    Tendsto (fun n => ∫ x, energy (trim n g) x ∂μ) atTop (𝓝 (∫ x, energy g x ∂μ)) := by
  obtain ⟨K,hk,hK⟩ := probe_derivative d
  refine tendsto_integral_of_dominated_convergence
    (fun x => 2*K^2 * (1 + energy g x))
    (fun n => (energy_continuous (smooth hg n)).aestronglyMeasurable)
    (((integrable_const 1).add hi).const_mul _)
    (fun n => Eventually.of_forall (trim_energy hg hk hK n))
    (Eventually.of_forall fun x => ?_)
  exact tendsto_const_nhds.congr' ((energy_eventual hg x).mono (fun _ h => h.symm))

end Cutoff

end GaussianTilts.Transport
