module

public import GaussianTilts.BalancedEntropy
public import GaussianTilts.IntegrationByParts
public import GaussianTilts.Radial

@[expose] public section

/-! Gaussian integration by parts gives the exact interaction energy.
Projection perpendicular to the all-ones vector retains all of the
interaction and reduces the Gaussian second moment by one. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal BigOperators RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {m n : ℕ}

theorem inner_cross (u v : E m) :
    (∫ x, ⟪u,x⟫ * ⟪v,x⟫ ∂stdGaussian (E m)) = ⟪u,v⟫ := by
  have h := covarianceBilin_apply (IsGaussian.memLp_id (stdGaussian (E m)) 2
    (by norm_num)) u v
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  simpa [integral_id_stdGaussian] using h.symm

def interaction (ε : Word n) (l : ℝ) (x : E (2*n)) :=
  likelihood ε l x * ⟪direction ε - centre n l x,direction ε⟫

theorem interaction_integrable (hn : 0 < n) (ε : Word n) (l : ℝ) :
    Integrable (interaction ε l) (stdGaussian (E (2*n))) := by
  have hc := centre_continuous hn l
  have hl := (likelihood_lip hn ε l).continuous
  refine ((likelihood_integrable hn ε l).mul_const 2).mono'
    (Measurable.aestronglyMeasurable (by unfold interaction; fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [interaction,Real.norm_eq_abs,abs_mul,abs_of_pos (likelihood_pos _ _ _)]
  gcongr
  · exact (likelihood_pos _ _ _).le
  · exact (abs_real_inner_le_norm _ _).trans (by rw [direction_norm hn,mul_one]; exact gap_norm hn _ _ _)

theorem stein (hn : 0 < n) (ε : Word n) (l : ℝ) :
    (∫ x, likelihood ε l x * ⟪direction ε,x⟫ ∂stdGaussian (E (2*n))) =
      l * ∫ x, interaction ε l x ∂stdGaussian (E (2*n)) := by
  have h := Interpolation.ibp (likelihoodTest hn ε l) (dual (direction ε))
  refine h.trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (∫ y, fderiv ℝ (likelihood ε l) x y * dual (direction ε) y
    ∂stdGaussian (E (2*n))) = _
  simp only [(likelihood_hasFDerivAt ε l x).fderiv,_root_.smul_apply,
    smul_eq_mul,dual_apply,mul_assoc,integral_const_mul,inner_cross,interaction]
  ring

theorem feature_integrable (hn : 0 < n) (ε : Word n) (l : ℝ) :
    Integrable (fun x => likelihood ε l x * ⟪direction ε,x⟫) (stdGaussian (E (2*n))) :=
  Interpolation.test_linear_int (likelihoodTest hn ε l) (dual (direction ε))

theorem centre_integrable (hn : 0 < n) (l : ℝ) :
    Integrable (fun x => ⟪centre n l x,x⟫) (stdGaussian (E (2*n))) := by
  simp_rw [centre_inner]
  exact integrable_expect (fun ε => feature_integrable hn ε l)

theorem centre_energy (hn : 0 < n) (l : ℝ) :
    (∫ x, ⟪centre n l x,x⟫ ∂stdGaussian (E (2*n))) = l * energy n l := by
  simp_rw [centre_inner]
  rw [integral_expect (fun ε => feature_integrable hn ε l)]
  simp_rw [stein hn _ l]
  rw [← mul_expect,← integral_expect (fun ε => interaction_integrable hn ε l)]
  simp only [interaction,gap_mean hn,energy]

def recenter (n : ℕ) (x : E (2*n)) := x - ⟪flat n,x⟫ • flat n

theorem centre_recenter (n : ℕ) (l : ℝ) (x : E (2*n)) :
    ⟪centre n l x,recenter n x⟫ = ⟪centre n l x,x⟫ := by
  simp [recenter,inner_sub_right,real_inner_smul_right,centre_flat]

theorem recenter_sq (hn : 0 < n) (x : E (2*n)) :
    ‖recenter n x‖^2 = ‖x‖^2 - ⟪flat n,x⟫^2 := by
  rw [recenter,norm_sub_sq_real,real_inner_smul_right,real_inner_comm (flat n) x,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,flat_sq hn]
  ring

theorem recenter_sq_integrable (hn : 0 < n) :
    Integrable (fun x => ‖recenter n x‖^2) (stdGaussian (E (2*n))) := by
  simp_rw [recenter_sq hn]
  exact (IsGaussian.memLp_id _ 2 (by norm_num)).norm.integrable_sq.sub
    (IsGaussian.memLp_dual _ (dual (flat n)) 2 (by norm_num)).integrable_sq

theorem recenter_mean (hn : 0 < n) :
    (∫ x, ‖recenter n x‖^2 ∂stdGaussian (E (2*n))) = 2 * (n:ℝ) - 1 := by
  simp_rw [recenter_sq hn]
  rw [integral_sub]
  · have h := Interpolation.functional_second (dual (flat n))
    rw [dual_norm,flat_sq hn] at h
    have k := norm_sq_mean (2*n)
    push_cast at k
    exact congrArg₂ (· - ·) k h
  · exact (IsGaussian.memLp_id _ 2 (by norm_num)).norm.integrable_sq
  · exact (IsGaussian.memLp_dual _ (dual (flat n)) 2 (by norm_num)).integrable_sq

end GaussianTilts.Paper.Balanced
