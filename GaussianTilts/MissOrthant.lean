module

public import GaussianTilts.MissUniform
public import GaussianTilts.Additional
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {μ : Measure (Space n)}

/-- Factor any centered Gaussian as the image of a standard Gaussian.
No nondegeneracy of the covariance is used. -/
theorem centered_factor [IsGaussian μ] (hm : (∫ x, x ∂μ) = 0) :
    ∃ T : Space n →L[ℝ] Space n, μ = (gaussian n).map T := by
  let S : Matrix (Fin n) (Fin n) ℝ := (toEuclideanCLM (𝕜 := ℝ)).symm (covarianceOperator μ)
  have hS : toEuclideanCLM (𝕜 := ℝ) S = covarianceOperator μ :=
    (toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
  have hpos : S.PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,hS]
    exact isPositive_covarianceOperator
  have he : μ = multivariateGaussian 0 S := by
    apply IsGaussian.ext
    · rw [integral_id_multivariateGaussian']
      exact hm
    · ext x y
      rw [covarianceBilin_multivariateGaussian hpos,← inner_toEuclideanCLM,hS,
        real_inner_comm,covarianceOperator_inner IsGaussian.memLp_two_id,covarianceBilin_comm,
        covarianceBilin_apply IsGaussian.memLp_two_id]
      simp only [id_eq,hm,sub_zero]
  refine ⟨toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S),?_⟩
  rw [he,multivariateGaussian,gaussian]
  simp

theorem unit_directions [IsGaussian μ] (hm : (∫ x, x ∂μ) = 0)
    (hv : ∀ i, Var[fun x => x i; μ] = 1) :
    ∃ v : Fin n → Space n, (∀ i, ‖v i‖ = 1) ∧
      ∀ u : ℝ, μ.real {x | ∀ i, x i ≤ u} = (gaussian n).real (orthant v u) := by
  obtain ⟨T,hT⟩ := centered_factor hm
  let v := fun i => T.adjoint (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hp (i : Fin n) (x : Space n) : project (v i) x = (T x) i := by
    unfold project v
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [PiLp.inner_apply]
  refine ⟨v,?_,?_⟩
  · intro i
    have he : ‖v i‖^2 = 1 := by
      calc
        _ = ‖InnerProductSpace.toDual ℝ (Space n) (v i)‖^2 := by simp
        _ = Var[fun x => project (v i) x; gaussian n] :=
          (variance_dual_stdGaussian _).symm
        _ = Var[fun x => x i; μ] := by
          rw [hT,variance_map (by fun_prop) T.continuous.aemeasurable]
          simp only [Function.comp_def,hp]
        _ = 1 := hv i
    nlinarith [norm_nonneg (v i)]
  · intro u
    have hs : MeasurableSet {x : Space n | ∀ i, x i ≤ u} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le
        (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable measurable_const
    rw [hT,measureReal_def,Measure.map_apply T.continuous.measurable hs,measureReal_def]
    have hs' : T ⁻¹' {x | ∀ i, x i ≤ u} = orthant v u := by
      ext x
      simp only [orthant,mem_preimage,mem_ofPred_eq,hp]
    rw [hs']

end GaussianTilts.Miss

namespace GaussianTilts.Paper

/-- A uniform large-threshold bound for arbitrary centered jointly Gaussian
families of unit variance, including singular covariance matrices. -/
theorem orthant : OrthantClaim := by
  intro δ hδ
  filter_upwards [Miss.projected_orthant δ hδ] with u hu
  intro n _ μ hμ hm hv
  obtain ⟨v,hv',he⟩ := Miss.unit_directions hm hv
  rw [he,neg_mul]
  have hx := hu n n v hv'
  rw [tail_eq] at hx
  exact hx

end GaussianTilts.Paper
