module

public import GaussianTilts.TransportExtensionVariance
public import GaussianTilts.TransportExtensionTrace

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! The least admissible Poincaré constant for finite-energy C¹ tests.
The extended value ∞ is used if no finite constant works. -/

variable {d : ℕ} {g : Space d → ℝ} {x : Space d} {μ : Measure (Space d)} {n : ℕ}
variable {D A b L ξ : ℝ} {f : Space d → ℝ}

def bestConstant (μ : Measure (Space d)) : ℝ≥0∞ :=
  sInf {a | ∃ D : ℝ, FinitePoincare μ D ∧ a = ENNReal.ofReal D}

theorem best_le (h : FinitePoincare μ D) :
    bestConstant μ ≤ ENNReal.ofReal D := sInf_le ⟨D,h,rfl⟩

theorem le_best {c : ℝ} (h : ∀ D, FinitePoincare μ D → c ≤ D) :
    ENNReal.ofReal c ≤ bestConstant μ := by
  apply le_sInf
  rintro _ ⟨D,hD,rfl⟩
  exact ENNReal.ofReal_mono (h D hD)

/-- The infimum is attained whenever the admissible set is nonempty. -/
theorem best_valid (h : FinitePoincare μ D) :
    FinitePoincare μ (bestConstant μ).toReal := by
  have hn := (best_le h).trans_lt ENNReal.ofReal_lt_top
  refine ⟨ENNReal.toReal_nonneg,fun g hg hi => ⟨(h.2 g hg hi).1,?_⟩⟩
  have he : 0 ≤ ∫ x, energy g x ∂μ := integral_nonneg (energy_nonneg g)
  rcases he.eq_or_lt with he|he
  · simpa only [← he,mul_zero] using (h.2 g hg hi).2
  have hle : ENNReal.ofReal (Var[g; μ] / ∫ x, energy g x ∂μ) ≤ bestConstant μ :=
    le_best (fun _ hD => (div_le_iff₀ he).mpr (hD.2 g hg hi).2)
  rw [← div_le_iff₀ he]
  exact (ENNReal.ofReal_le_iff_le_toReal hn.ne).mp hle

theorem mixture_best (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hA : 0 ≤ A) (hb : b ≤ A) :
    bestConstant (mixture f b) ≤ ENNReal.ofReal (gapConstant A * gapScale L) ∧
    FinitePoincare (mixture f b) (bestConstant (mixture f b)).toReal :=
  ⟨best_le (mixture_finite_poincare hL hξ hf hA hb),
    best_valid (mixture_finite_poincare hL hξ hf hA hb)⟩

theorem linearTilt_eq (L : ℝ) : linearTilt L = fun x : Space 1 => L * x 0 := by
  funext x
  simp [linearTilt,coord,project,axis,EuclideanSpace.inner_single_left]

/-- The same smooth one-dimensional witness forces the matching lower
bound on the least constant for the enlarged test class. -/
theorem linear_best_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 1 ≤ L →
      ENNReal.ofReal (c * gapScale L) ≤ bestConstant (mixture (linearTilt L) 0) := by
  obtain ⟨K,hk,hK⟩ := transition_bound
  have hp : 0 < K := by linarith
  have hc := mul_pos (sq_pos_of_pos hp) bandConstant_pos
  refine ⟨(1/8)/(K^2*bandConstant), by positivity, fun L hL => le_best ?_⟩
  intro D hD
  have := mixture_probability (linear_input hL).probability 0
  have h := (test_variance_lower hL).trans (hD.smooth.2 _ (test_smooth L) (test_bounded hL))
  have he := h.trans (mul_le_mul_of_nonneg_left (test_energy_upper hL hk hK) hD.1)
  rw [div_mul_eq_mul_div,div_le_iff₀ hc]
  refine (mul_le_mul_of_nonneg_right he (gapScale_positive hL).le).trans_eq ?_
  have hl : 0 < L := by linarith
  rw [gapScale,Real.exp_neg]
  field_simp

theorem linear_best_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      let M := mixture (fun x : Space 1 => L * x 0) 0
      ENNReal.ofReal (c * (Real.exp (L^2/8)/L)) ≤ bestConstant M ∧
      bestConstant M ≤ ENNReal.ofReal (C * (Real.exp (L^2/8)/L)) ∧
      FinitePoincare M (bestConstant M).toReal := by
  obtain ⟨c,hc,h⟩ := linear_best_lower
  refine ⟨c,gapConstant 0,hc,gapConstant_positive _,fun L hL => ?_⟩
  have hin := linear_input hL
  have ho : IsObserved (L^2) 0 (linearTilt L) :=
    ⟨hin.measurable,_,by rw [Real.sqrt_sq (by linarith : 0 ≤ L)]; exact hin,fun x => by simp⟩
  rw [← linearTilt_eq]
  exact ⟨h L hL,mixture_best hL zero_le_one ho le_rfl le_rfl⟩

end GaussianTilts.Transport
