module

public import GaussianTilts.MissJointBump
public import GaussianTilts.TransportSplit

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

open Transport
variable {k m d : ℕ}

/-- In the hard instances, disjoint coordinate blocks replace a limiting
configuration of nearly orthogonal directions. -/
def block (i : Fin k) (x : Space (k*m)) : Space m :=
  WithLp.toLp 2 (fun j => x (finProdFinEquiv (i,j)))

@[fun_prop] theorem block_continuous (i : Fin k) : Continuous (block (m := m) i) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
  exact continuous_pi fun j =>
    PiLp.continuous_apply 2 (fun _ => ℝ) (finProdFinEquiv (i,j))

theorem blocks_sum (x y : Space (k*m)) :
    (∑ i : Fin k, ‖block (m := m) i x - block i y‖^2) = ‖x-y‖^2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [← finProdFinEquiv.sum_comp (fun i => ‖(x-y) i‖^2),Fintype.sum_prod_type]
  rfl

theorem block_preserving (i : Fin k) :
    MeasurePreserving (block i) (gaussian (k*m)) (gaussian m) := by
  let μ := fun _ : Fin (k*m) => seedLaw
  let u := fun j : Fin m => finProdFinEquiv (i,j)
  have hu : Function.Injective u := fun _ _ e => (Prod.mk.inj (finProdFinEquiv.injective e)).2
  have h : MeasurePreserving (fun x : Fin (k*m) → ℝ => fun j => x (u j))
      (coordinates (k*m)) (coordinates m) := by
    refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (u j)),?_⟩
    have hi := (iIndepFun_pi (μ := μ) (X := fun _ => id)
      (fun _ => aemeasurable_id)).precomp hu
    refine (hi.map_fun_eq_pi_map (fun j => (measurable_pi_apply (u j)).aemeasurable)).trans ?_
    exact congrArg Measure.pi (funext fun j => (measurePreserving_eval μ (u j)).map_eq)
  have ht : MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → Space m)
      (coordinates m) (gaussian m) :=
    ⟨(PiLp.continuous_toLp 2 (fun _ => ℝ)).measurable,map_pi_eq_stdGaussian⟩
  refine ⟨(block_continuous _).measurable,?_⟩
  rw [gaussian,← map_pi_eq_stdGaussian,Measure.map_map (block_continuous _).measurable
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).measurable]
  exact (ht.comp h).map_eq

theorem join_preserving : MeasurePreserving (fun p : Space d × ℝ => join p.1 p.2)
    ((gaussian d).prod seedLaw) (gaussian (d+1)) := by
  refine ⟨join_continuous.measurable,?_⟩
  ext s hs
  let F := s.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator hs
  have h := lintegral_join hf
  have eq := lintegral_map (μ := (gaussian d).prod seedLaw) hf join_continuous.measurable
  have h₂ := (eq.trans (lintegral_prod _ (hf.comp join_continuous.measurable).aemeasurable)).trans h.symm
  simpa [F,lintegral_indicator hs] using h₂

theorem integral_join (F : Space (d+1) → ℝ) (hf : Integrable F (gaussian (d+1))) :
    (∫ z, F z ∂gaussian (d+1)) = ∫ x, ∫ y, F (join x y) ∂seedLaw ∂gaussian d := by
  have h := join_preserving (d := d)
  have hm : AEStronglyMeasurable F (((gaussian d).prod seedLaw).map
      (fun p => join p.1 p.2)) := h.map_eq.symm ▸ hf.aestronglyMeasurable
  exact (congrArg (fun μ => ∫ z, F z ∂μ) h.map_eq.symm).trans
    ((integral_map h.measurable.aemeasurable hm).trans
      (integral_prod _ ((h.integrable_comp hf.aestronglyMeasurable).mpr hf)))

end GaussianTilts.Miss.Joint
