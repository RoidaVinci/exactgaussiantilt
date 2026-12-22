module

public import GaussianTilts.PoolTicketCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Play

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

variable [IsProbabilityMeasure μ]

def offered (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    (ψ : E d → ℝ≥0∞) (m : Mark d) :=
  passes hp M μ m * ψ m.1.1

theorem offered_m (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] {ψ : E d → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable (offered hp M μ ψ) :=
  (passes_m hp M μ).mul (hψ.comp measurable_fst.fst)

theorem conditional_test (hp : p.Valid) (h : Implements D f M μ ν)
    (ψ : E d → ℝ≥0∞) {z : Pool d} (hz : high f z) :
    ENNReal.ofReal p.total * (∫⁻ x, ENNReal.ofReal (M.S z x) *
      offered hp M μ ψ (z,H f z,M.S z x) ∂μ) =
    ENNReal.ofReal (residual f z) * ψ z.1 := by
  have hu : Measurable (fun x => ENNReal.ofReal (M.S z x) *
      passes hp M μ (z,H f z,M.S z x)) :=
    (Ledger.s_m M z).ennreal_ofReal.mul ((passes_m hp M μ).comp
      (measurable_const.prodMk (measurable_const.prodMk (Ledger.s_m M z))))
  simp only [offered,← mul_assoc]
  rw [lintegral_mul_const _ hu,← mul_assoc,conditional_accept hp h hz]

theorem accepted (hp : p.Valid) (h : Implements D f M μ ν) (hf : Measurable f)
    (ψ : E d → ℝ≥0∞) :
    ENNReal.ofReal p.total * weighted f M μ (offered hp M μ ψ) =
    ∫⁻ z, ENNReal.ofReal (residual f z) * ψ z.1 ∂poolLaw d := by
  rw [weighted,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,Ledger.active_eq hf]
  refine lintegral_congr fun z => ?_
  by_cases hz : high f z
  · rw [ite_eq_left hz]
    exact conditional_test hp h ψ hz
  · have hs : residual f z = 0 := max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr (not_lt.mp hz)))
    rw [ite_eq_right hz,hs,ENNReal.ofReal_zero,zero_mul]

end Play

end GaussianTilts.Paper.Balanced.Wrapper
