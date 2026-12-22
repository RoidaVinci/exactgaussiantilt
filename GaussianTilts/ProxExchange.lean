module

public import GaussianTilts.ProxKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G : ℝ} {V v u : E d → ℝ}

def base (d : ℕ) := (gaussian d).prod (volume : Measure (E d))

def shear (G : ℝ) (p : E d × E d) := (-p.1,shift G p.2 p.1)

theorem shear_law (G : ℝ) : MeasurePreserving (shear G) (base d) (base d) := by
  have hn : MeasurePreserving Neg.neg (gaussian d) (gaussian d) :=
    ⟨measurable_neg,stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  exact hn.skew_product (g := fun z x => shift G x z) (by unfold Function.uncurry shift; fun_prop)
    (Eventually.of_forall fun z => (measurePreserving_add_right volume (G⁻¹ • z)).map_eq)

theorem undo (G : ℝ) (x z : E d) : shift G (shift G x z) (-z) = x := by
  simp [shift]

def massV (V : E d → ℝ) := ∫ x, exp (-V x)

theorem equilibrium_eq (V v : E d → ℝ) :
    (∫ x, v x ∂equilibrium V) = (∫ x, exp (-V x) * v x) / massV V := by
  rw [equilibrium,integral_tilted,← integral_div]
  simp_rw [smul_eq_mul,div_mul_eq_mul_div]
  rfl

/-- Reflect the residual and translate Lebesgue measure. This changes
the integration variable from the original point x to the observation y. -/
theorem exchange (h : admissible G V) (hv : BM v) (hu : BM u) :
    (∫ x, v x * blur G u x ∂equilibrium V) =
      (∫ y, (∫ z, exp (weight G V y z) * v (shift G y z) ∂gaussian d) * u y) / massV V := by
  let f : E d × E d → ℝ := fun p => exp (-V p.2) * v p.2 * u (shift G p.2 p.1)
  have hi : Integrable f (base d) :=
    (hu.comp (by unfold shift; fun_prop)).int_mul ((hv.int_mul h.2).comp_snd (gaussian d))
  have hm := shear_law (d := d) G
  have hj := hm.integrable_comp_of_integrable hi
  have he : (∫ p, f p ∂base d) = ∫ p, (f ∘ shear G) p ∂base d := by
    have hh : AEStronglyMeasurable f ((base d).map (shear G)) := hm.map_eq.symm ▸ hi.1
    exact (congrArg (fun μ => ∫ p, f p ∂μ) hm.map_eq).symm.trans
      (integral_map hm.measurable.aemeasurable hh)
  rw [equilibrium_eq]
  congr 1
  refine Eq.trans ?_ (he.trans ?_)
  · rw [base, integral_prod_symm _ hi]
    simp only [f,integral_const_mul,blur,mul_assoc]
  · rw [base, integral_prod_symm _ hj]
    simp only [f, Function.comp_apply, shear, undo, integral_mul_const, weight]

theorem cond_mass (hG : 0 < G) (h : Lip G V) (y : E d) (v : E d → ℝ) :
    (∫ z, exp (weight G V y z) * v (shift G y z) ∂gaussian d) =
      (∫ z, exp (weight G V y z) ∂gaussian d) * cond G V v y := by
  have hp : 0 < Z (weight G V y) := integral_exp_pos (unit hG h y).integrable_exp
  rw [cond_eq]
  exact (mul_div_cancel₀ _ hp.ne').symm

theorem duality (hG : 0 < G) (h : admissible G V) (hv : BM v) (hu : BM u) :
    (∫ x, v x * blur G u x ∂equilibrium V) =
    ∫ x, blur G (fun y => cond G V v y * u y) x ∂equilibrium V := by
  have he := exchange h (bm_const 1) ((cond_bm hG h.1 hv).mul hu)
  simp only [one_mul,mul_one] at he
  rw [exchange h hv hu,he]
  simp_rw [cond_mass hG h.1 _ v, mul_assoc]

end GaussianTilts.Paper.Prox
