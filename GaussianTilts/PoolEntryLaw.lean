module

public import GaussianTilts.PoolEntry

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Start
open Leave (immediate pureWeight read)

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

def branchWeight (M : Data d F R) (f : E d → ℝ) (μ : Measure F)
    (φ : Mark d → ℝ≥0∞) :=
  ∫⁻ z, ∫⁻ t, ENNReal.ofReal (M.S z t-4.65) * φ (z,H f z,M.S z t) ∂μ ∂Ledger.active f

theorem reverse_law (h : Implements D f M μ ν) (hf : Measurable f)
    (ψ : E d → ℝ≥0∞) {φ : Mark d → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ t, read ψ φ (fromReverse (M.hit t)) ∂ν) = branchWeight M f μ φ := by
  have he : read ψ φ ∘ fromReverse = observe φ := by
    funext y
    cases y <;> rfl
  rw [branchWeight,Ledger.active_eq hf,← h.law φ hφ,← he]
  rfl

theorem split_weight (M : Data d F R) (f : E d → ℝ) (μ : Measure F)
    {φ : Mark d → ℝ≥0∞} (hφ : Measurable φ) (z : Pool d) :
    (∫⁻ t, ENNReal.ofReal (M.S z t) * φ (z,H f z,M.S z t) ∂μ) =
      ENNReal.ofReal 4.65 * (∫⁻ t, φ (z,H f z,M.S z t) ∂μ) +
      (∫⁻ t, ENNReal.ofReal (M.S z t-4.65) * φ (z,H f z,M.S z t) ∂μ) := by
  have hm : Measurable (fun t => ENNReal.ofReal 4.65 * φ (z,H f z,M.S z t)) :=
    measurable_const.mul (hφ.comp
      (measurable_const.prodMk (measurable_const.prodMk (Ledger.s_m M z))))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hm]
  refine lintegral_congr fun t => ?_
  rw [← add_mul,← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 4.65)
    (sub_nonneg.mpr (M.floor z t)),add_sub_cancel]

theorem weight_law (M : Data d F R) (μ : Measure F) [IsProbabilityMeasure μ]
    (hf : Measurable f) {φ : Mark d → ℝ≥0∞} (hφ : Measurable φ) :
    Play.weighted f M μ φ =
      ENNReal.ofReal 4.65*pureWeight M f μ φ + branchWeight M f μ φ := by
  have hm : Measurable (fun z => ENNReal.ofReal 4.65 *
      (∫⁻ t, φ (z,H f z,M.S z t) ∂μ)) :=
    measurable_const.mul ((Leave.afterPlain_m M hφ).comp (measurable_id.prodMk (H_meas hf)))
  rw [Play.weighted,pureWeight,branchWeight,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hm]
  exact lintegral_congr (split_weight M f μ hφ)

theorem entry_law [IsProbabilityMeasure μ] (hp : p.Valid) (h : Implements D f M μ ν)
    (hf : Measurable f) {ψ : E d → ℝ≥0∞} {φ : Mark d → ℝ≥0∞}
    (hψ : Measurable ψ) (hφ : Measurable φ) :
    (∫⁻ t, read ψ φ (output hp M f t) ∂law d p μ ν) =
      immediate f ψ + ENNReal.ofReal p.total * Play.weighted f M μ φ := by
  have hm : Measurable (fun t => read ψ φ (output hp M f t)) :=
    (Leave.read_m hψ hφ).comp (output_m hp M hf)
  rw [integral_law _ _ _ hm]
  simp only [output,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  rw [Leave.ordinary_law hp M μ hf hψ hφ,reverse_law h hf ψ hφ,
    weight_law M μ hf hφ,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4.65)]
  ring

end Start

end GaussianTilts.Paper.Balanced.Wrapper
