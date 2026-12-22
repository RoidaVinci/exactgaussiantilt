module

public import GaussianTilts.Radial

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Finite Gaussian products and orthogonal involutions.
All distributions here are unconditional, before any stopping or radial event. -/

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem stdGaussian_pair :
    ((stdGaussian E).prod (stdGaussian F)).map (WithLp.toLp 2) =
      stdGaussian (WithLp 2 (E × F)) := by
  apply Measure.ext_of_charFun
  ext1 t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have he : ‖t‖^2 = ‖t.ofLp.1‖^2 + ‖t.ofLp.2‖^2 := WithLp.prod_norm_sq_eq_of_L2 _
  have he' := congrArg Complex.ofReal he
  push_cast at he'
  rw [he']
  ring

theorem stdGaussian_family {ι : Type*} [Fintype ι] :
    (Measure.pi (fun _ : ι => stdGaussian E)).map (WithLp.toLp 2) =
      stdGaussian (PiLp 2 (fun _ : ι => E)) := by
  apply Measure.ext_of_charFun
  ext1 t
  rw [charFun_pi, charFun_stdGaussian]
  simp_rw [charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  have he' := congrArg Complex.ofReal (PiLp.norm_sq_eq_of_L2 _ t)
  push_cast at he'
  rw [he', ← Finset.sum_div, ← Finset.sum_neg_distrib]

theorem orthogonal_involution {f : E × F → E × F}
    (hadd : ∀ x y, f (x+y) = f x + f y)
    (hsmul : ∀ (s : ℝ) x, f (s • x) = s • f x)
    (hpow : ∀ x, ‖(f x).1‖^2 + ‖(f x).2‖^2 = ‖x.1‖^2 + ‖x.2‖^2)
    (hinv : Function.Involutive f) :
    MeasurePreserving f ((stdGaussian E).prod (stdGaussian F))
      ((stdGaussian E).prod (stdGaussian F)) := by
  let L : WithLp 2 (E × F) →ₗ[ℝ] WithLp 2 (E × F) :=
    { toFun := fun x => WithLp.toLp 2 (f x.ofLp)
      map_add' := fun x y => by simp [hadd]
      map_smul' := fun s x => by simp [hsmul] }
  have hinv' : Function.Involutive L := by
    intro x
    change WithLp.toLp 2 (f (f x.ofLp)) = x
    rw [hinv x.ofLp, WithLp.toLp_ofLp]
  let A : WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F) :=
    ⟨LinearEquiv.ofInvolutive L hinv', fun x => by
      change ‖WithLp.toLp 2 (f x.ofLp)‖ = ‖x‖
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
      exact congrArg Real.sqrt (hpow x.ofLp)⟩
  have hto := (WithLp.prod_continuous_toLp 2 E F).measurable
  have hfrom := (WithLp.prod_continuous_ofLp 2 E F).measurable
  have hA := A.continuous.measurable
  have hμ := stdGaussian_map A
  have hgf : WithLp.ofLp ∘ A ∘ WithLp.toLp 2 = f := by rfl
  rw [← hgf]
  refine ⟨hfrom.comp (hA.comp hto), ?_⟩
  rw [← Measure.map_map hfrom (hA.comp hto), ← Measure.map_map hA hto, stdGaussian_pair,
    hμ, ← stdGaussian_pair, Measure.map_map hfrom hto,
    show WithLp.ofLp ∘ WithLp.toLp 2 = (id : E × F → E × F) from rfl, Measure.map_id]

end GaussianTilts.Local
