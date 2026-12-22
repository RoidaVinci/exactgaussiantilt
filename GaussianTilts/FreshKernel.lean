module

public import GaussianTilts.Additional
public import GaussianTilts.PaperMinimax
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Fresh

variable {d : ℕ} {K : Kernel (E d) ℝ} [IsMarkovKernel K]
  {f : E d → ℝ} {ξ B : ℝ}

theorem effective_measurable (K : Kernel (E d) ℝ) : Measurable (effective K) :=
  (Real.continuous_exp.stronglyMeasurable.integral_kernel (κ := K)).measurable.log

theorem Support.integrable (h : Support K f ξ) (x : E d) :
    Integrable Real.exp (K x) := by
  refine Integrable.of_bound Real.continuous_exp.aestronglyMeasurable
    (Real.exp (f x + ξ)) ?_
  filter_upwards [h x] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  linarith [(abs_le.mp hy).2]

theorem Support.mean (h : Support K f ξ) (x : E d) :
    Real.exp (effective K x) = ∫ y, Real.exp y ∂K x :=
  Real.exp_log (integral_exp_pos (f := id) (h.integrable x))

theorem Support.close (h : Support K f ξ) (x : E d) :
    |effective K x - f x| ≤ ξ := by
  have hi := h.integrable x
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, ← Real.exp_le_exp, h.mean x]
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae (integrable_const (μ := K x) (Real.exp (-ξ + f x))) hi
        ((h x).mono fun y hy => Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).1]))
  · rw [sub_le_iff_le_add, ← Real.exp_le_exp, h.mean x]
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hi (integrable_const (μ := K x) (Real.exp (ξ + f x)))
        ((h x).mono fun y hy => Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).2]))

theorem Support.observed (h : Support K f ξ) (hf : Lip (√B) f) :
    Observed B ξ (effective K) :=
  ⟨effective_measurable K, f, hf, h.close⟩

theorem Support.constant_noise (h : Support K f ξ) (hf : Lip (√B) f)
    (he : ∃ ν : Measure ℝ, ∀ x, (K x).map (fun y => y - f x) = ν) :
    tilt (effective K) = tilt f := by
  obtain ⟨ν,hν⟩ := he
  have hshift : effective K = f + (fun _ => Real.log (∫ y, Real.exp y ∂ν)) := by
    funext x
    have he' : (∫ y, Real.exp y ∂ν) = Real.exp (effective K x - f x) := by
      rw [← hν x, integral_map (show Measurable (fun y : ℝ => y - f x) from measurable_id.sub_const _).aemeasurable
        Real.continuous_exp.aestronglyMeasurable]
      simp_rw [Real.exp_sub]
      rw [integral_div, h.mean]
    simp only [Pi.add_apply, he', Real.log_exp]
    ring
  have hi := ((lip_iff (Real.sqrt_nonneg _)).mp hf).integrable_exp
  have := isProbabilityMeasure_tilted hi
  change (gaussian d).tilted (effective K) = (gaussian d).tilted f
  rw [hshift, ← tilted_tilted hi, tilted_const]

theorem Support.table_ae (h : Support K f ξ) (site : Cell d → E d) :
    ∀ᵐ v ∂tables site K, ∀ i, |v i - f (site i)| ≤ ξ := by
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval_infinitePi (fun i => K (site i)) i).quasiMeasurePreserving.ae
    (h (site i))

theorem unread (site : Cell d → E d) (K : Kernel (E d) ℝ) [IsMarkovKernel K] :
    Unread site K := by
  intro i H s hH hs hfixed
  let S : Set (Cell d) := {j | j ≠ i}
  let T : Set (Cell d) := {i}
  let extend : (S → ℝ) → Table d :=
    fun w j => if h : j ≠ i then w ⟨j,h⟩ else 0
  have hm : Measurable extend := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j ≠ i
    · simp only [extend, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [extend, dite_eq_right h]
      exact measurable_const
  have hind : iIndepFun (fun i (v : Table d) => v i) (tables site K) :=
    iIndepFun_infinitePi (P := fun i => K (site i)) (X := fun _ y => y)
      (fun _ => measurable_id)
  have hst : Disjoint S T := Set.disjoint_left.mpr fun _ hj ht => hj ht
  have h := (hind.indepFun_set S T hst (fun j => measurable_pi_apply j)).comp hm
    (measurable_pi_apply (⟨i,rfl⟩ : T))
  have e : (fun v : Table d => extend (fun j : S => v j)) ⁻¹' H = H := by
    ext v
    have hv : extend (fun j : S => v j) = Function.update v i 0 := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [extend]
      · simp [extend,hji]
    exact (show extend (fun j : S => v j) ∈ H ↔ v ∈ H by rw [hv,hfixed])
  have eq := h.measure_inter_preimage_eq_mul H s hH hs
  change tables site K (((fun v : Table d => extend (fun j : S => v j)) ⁻¹' H) ∩
    (fun v : Table d => v i) ⁻¹' s) =
    tables site K ((fun v : Table d => extend (fun j : S => v j)) ⁻¹' H) *
    tables site K ((fun v : Table d => v i) ⁻¹' s) at eq
  rw [e, ← Measure.map_apply (measurable_pi_apply i) hs, tables, Measure.infinitePi_map_eval] at eq
  exact eq

end GaussianTilts.Paper.Fresh
