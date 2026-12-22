module

public import GaussianTilts.ProxStationary
public import GaussianTilts.PilotEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

open Transport Interpolation
variable {d : ℕ} {G α : ℝ} {V v : E d → ℝ}

def stretch (G : ℝ) (y : E d) := (Real.cos (angle G))⁻¹ • y

theorem stretch_m (G : ℝ) : Measurable (stretch (d := d) G) := by
  unfold stretch
  fun_prop

theorem stretch_obs (hG : 0 < G) (x z : E d) :
    stretch G (observation G x z) = shift G x z := by
  have hs : 0 < Real.sin (angle G) := by rw [angle_sin]; positivity
  have hc : 0 < Real.cos (angle G) := by rw [angle_cos]; positivity
  have he : (Real.cos (angle G))⁻¹ * Real.sin (angle G) = G⁻¹ := by
    rw [angle_cos]
    field_simp
  rw [stretch,observation,arc,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hc.ne',one_smul,he]
  rfl

theorem as_noise (hG : 0 < G) (v : E d → ℝ) :
    blur G v = noise G (fun y => v (stretch G y)) := by
  funext x
  simp only [noise,blur,stretch_obs hG]

theorem blur_smooth (hG : 0 < G) (hv : BM v) :
    ContDiff ℝ 1 (blur G v) ∧ testBound (blur G v) := by
  rw [as_noise hG]
  have h := hv.comp (stretch_m G)
  exact ⟨noise_contDiff h _,noise_testBound h _⟩

theorem blur_gradient (hG : 0 < G) (hv : BM v) (x : E d) :
    ‖fderiv ℝ (blur G v) x‖ ^ 2 ≤
      G ^ 2 * (blur G (fun y => v y ^ 2) x - (blur G v x)^2) := by
  rw [as_noise hG,as_noise hG]
  exact noise_grad_le (hv.comp (stretch_m G)) G x

theorem gradient_energy (hG : 0 < G) (h : admissible G V) (hv : BM v) :
    dirichlet (equilibrium V) (step G V v) ≤
      G^2 * ((∫ x, v x * step G V v x ∂equilibrium V) -
        second (equilibrium V) (step G V v)) := by
  have := equilibrium_prob h
  have hu := cond_bm hG h.1 hv
  have h₁ := (blur_bm G hu.sq).int (equilibrium V)
  have h₂ := (step_bm hG h.1 hv).sq.int (equilibrium V)
  obtain ⟨hs,hb⟩ := blur_smooth hG hu
  rw [cross_eq hG h hv, second, ← integral_sub h₁ h₂, ← integral_const_mul]
  exact integral_mono (energy_integrable hs hb _) ((h₁.sub h₂).const_mul _) (blur_gradient hG hu)

theorem variance_step (hG : 0 < G) (h : admissible G V) (ha : 0 < α)
    (hp : Poincare (equilibrium V) α⁻¹) (hv : BM v) :
    (1+α/G^2)*Var[step G V v; equilibrium V] ≤
      (∫ x, v x * step G V v x ∂equilibrium V) - (∫ x, v x ∂equilibrium V)^2 := by
  have := equilibrium_prob h
  obtain ⟨hs,hb⟩ := blur_smooth hG (cond_bm hG h.1 hv)
  have h₁ := (hp.2 (step G V v) hs (energy_integrable hs hb _)).2
  rw [le_inv_mul_iff₀ ha] at h₁
  have he := h₁.trans (gradient_energy hG h hv)
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < G^2)]
  refine he.trans_eq ?_
  rw [(step_bm hG h.1 hv).variance,stationary hG h hv,second]
  ring

end GaussianTilts.Paper.Prox
