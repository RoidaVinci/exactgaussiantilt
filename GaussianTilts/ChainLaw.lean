module

public import GaussianTilts.ChainShuffle

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Chain
variable {A X Z F R : Type} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R} {r : ℝ}
variable {Y W G T : Type} [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace G] [MeasurableSpace T]
  {Q : Measure W} {μG : Measure G} {νT : Measure T}

namespace Model
variable {M : Model X Z F R} {N : Model Y W G T} {b : X × Z → Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μG]

def forwardIntegrand (M : Model X Z F R) (x : X) (ψ : Z × ℝ → ℝ≥0∞) (t : Z × F) :=
  ENNReal.ofReal (M.S x t.1 t.2 / M.K) * ψ (t.1,M.S x t.1 t.2)

theorem forwardIntegrand_meas (M : Model X Z F R) (x : X)
    {ψ : Z × ℝ → ℝ≥0∞} (hψ : Measurable ψ) : Measurable (M.forwardIntegrand x ψ) :=
  ((M.S_meas x).div_const _).ennreal_ofReal.mul
    (hψ.comp (measurable_fst.prodMk (M.S_meas x)))

variable [Inhabited Z] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  [IsProbabilityMeasure νT]

/-- Sequential reverse trials retain the score in every successful report.
A failed prefix or suffix gives no mass, with no retry inside the chain. -/
theorem Law.seq (hM : M.Law P μ ν) (hN : N.Law Q μG νT) (hb : Measurable b) :
    (M.seq N b hb).Law (P.prod Q) (μ.prod μG) (ν.prod νT) := by
  intro x ψ hψ
  let U : Z × ℝ → T → ℝ≥0∞ := fun z v =>
    test ψ (pair (.inr z) (N.output (b (x,z.1)) v))
  have hU : Measurable (Function.uncurry U) := (test_meas hψ).comp
    (pair_meas (measurable_inr.comp measurable_fst) (N.mr.comp
      ((hb.comp (measurable_const.prodMk measurable_fst.fst)).prodMk measurable_snd)))
  let J (z : Z × ℝ) := ∫⁻ v, U z v ∂νT
  have hJ : Measurable J := hU.lintegral_prod_right'
  have ho : Measurable (fun p => test ψ ((M.seq N b hb).output x p)) :=
    (test_meas hψ).comp ((M.seq N b hb).output_meas _)
  rw [lintegral_prod _ ho.aemeasurable]
  have hj (v : R) :
      (∫⁻ t, test ψ ((M.seq N b hb).output x (v,t)) ∂νT) = test J (M.output x v) := by
    change (∫⁻ t, test ψ (pair (M.output x v)
      (N.output (b (x,fst (M.output x v))) t)) ∂νT) = _
    rcases he : M.output x v with a|⟨z,s⟩
    · simp
    · rfl
  simp_rw [hj]
  rw [hM x J hJ]
  refine Eq.trans ?_ (shuffle_integral P μ Q μG
    ((M.seq N b hb).forwardIntegrand_meas x hψ)).symm
  refine lintegral_congr fun z => lintegral_congr fun a => ?_
  let s := M.S x z a
  let y := b (x,z)
  let ψ' := fun q : W × ℝ => ψ ((z,q.1),s*q.2)
  have hψ' : Measurable ψ' :=
    hψ.comp ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.mul measurable_snd))
  have hj' : J (z,s) = ∫⁻ w, ∫⁻ u, ENNReal.ofReal (N.S y w u / N.K) * ψ' (w,N.S y w u)
      ∂μG ∂Q := by
    rw [← hN y ψ' hψ']
    refine lintegral_congr fun t => ?_
    change test ψ (pair (.inr (z,s)) (N.output y t)) = _
    rcases N.output y t with q|⟨w,d⟩ <;> rfl
  rw [hj',← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  change ENNReal.ofReal (s / M.K) * (ENNReal.ofReal (N.S y w u / N.K) *
    ψ ((z,w),s*N.S y w u)) =
    ENNReal.ofReal (s*N.S y w u / (M.K*N.K)) * ψ ((z,w),s*N.S y w u)
  rw [← mul_assoc,← ENNReal.ofReal_mul (div_nonneg (show 0 ≤ s from (M.pos _).le) M.kPos.le),
    div_mul_div_comm]

theorem Log.seq {L : X → Z → ℝ} {L' : Y → W → ℝ}
    (hM : M.Log μ L) (hN : N.Log μG L') (hb : Measurable b) :
    (M.seq N b hb).Log (μ.prod μG)
      (fun x z => L x z.1 + L' (b (x,z.1)) z.2) := by
  intro x z
  let y := b (x,z.1)
  have h₁ := hM x z.1
  have h₂ := hN y z.2
  have he (t : F × G) : Real.log ((M.seq N b hb).S x z t) =
      Real.log (M.S x z.1 t.1) + Real.log (N.S y z.2 t.2) :=
    Real.log_mul (M.pos _).ne' (N.pos _).ne'
  simp_rw [he]
  refine ⟨(h₁.1.comp_fst μG).add (h₂.1.comp_snd μ), ?_⟩
  rw [integral_add (h₁.1.comp_fst μG) (h₂.1.comp_snd μ),
    integral_fun_fst (fun a => Real.log (M.S x z.1 a)),
    integral_fun_snd (fun u => Real.log (N.S y z.2 u)),
    probReal_univ,probReal_univ,one_smul,one_smul]
  exact add_le_add h₁.2 h₂.2

end Model
end Chain
end GaussianTilts
