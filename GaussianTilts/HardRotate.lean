module

public import GaussianTilts.HardRead
public import GaussianTilts.TransportSplit
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

open Transport
variable {m : ℕ}

theorem norm_join (u : E m) (x : ℝ) : ‖join u x‖ ^ 2 = x^2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp

theorem inner_join (u : E m) (x : ℝ) (v : E (m+1)) :
    ⟪join u x,v⟫ = ⟪u,rest v⟫ + x * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply]
  simp [rest, mul_comm, add_comm]

def axis (m : ℕ) (x : ℝ) : E (m+1) := join 0 x

/-- Householder alignment, including the zero direction. -/
def turn (q : E (m+1)) : E (m+1) ≃ₗᵢ[ℝ] E (m+1) :=
  (Submodule.span ℝ {q - axis m ‖q‖})ᗮ.reflection

theorem turn_measurable :
    Measurable (fun t : E (m+1) × E (m+1) => turn t.1 t.2) := by
  let z := fun t : E (m+1) × E (m+1) => t.1 - axis m ‖t.1‖
  have hz : Measurable z :=
    measurable_fst.sub (join_measurable measurable_const measurable_fst.norm)
  have hi : Measurable (fun t => ⟪z t,t.2⟫) :=
    continuous_inner.measurable.comp (hz.prodMk measurable_snd)
  simp only [turn,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  exact (((((hi.div (hz.norm.pow_const 2)).smul hz).const_smul (2:ℕ)).sub measurable_snd).neg)

theorem turn_flip (q : E (m+1)) (v w : E (m+1)) :
    ⟪turn q v,w⟫ = ⟪v,turn q w⟫ := by
  simpa only [turn, Submodule.reflection_reflection] using
    (turn q).inner_map_map v (turn q w)

theorem turn_axis (q : E (m+1)) : turn q q = axis m ‖q‖ := by
  apply Submodule.reflection_sub
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [axis,norm_join]

theorem probe_turn (q : E (m+1)) (u : E m) (x : ℝ) :
    ⟪turn q (join u x),q⟫ = x * ‖q‖ := by
  rw [turn_flip, turn_axis, inner_join]
  simp [axis]

theorem volume_join {F : E (m+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ a : ℝ, ∫⁻ x : E m, F (join x a) := by
  have hM := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m+1) => (volume : Measure ℝ)) 0).symm
  have h' : Measurable (fun x : Fin (m+1) → ℝ => F (WithLp.toLp 2 x)) :=
    hF.comp (PiLp.continuous_toLp 2 (fun _ : Fin (m+1) => ℝ)).measurable
  refine ((PiLp.volume_preserving_toLp (Fin (m+1))).lintegral_comp hF).symm.trans ?_
  refine (hM.lintegral_comp h').symm.trans ?_
  refine (lintegral_prod _ (h'.comp hM.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun a => ?_
  have hg : Measurable (fun u : E m => F (join u a)) :=
    hF.comp (join_measurable measurable_id measurable_const)
  refine Eq.trans ?_ ((PiLp.volume_preserving_toLp _).lintegral_comp hg)
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
  rfl

theorem volume_turn (q : E (m+1)) {F : E (m+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ x : ℝ, ∫⁻ u : E m, F (turn q (join u x)) := by
  have h := (turn q).measurePreserving
  refine (h.lintegral_comp hF).symm.trans ?_
  exact volume_join (hF.comp h.measurable)

end GaussianTilts.Paper.Hard
