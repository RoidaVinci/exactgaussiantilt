module

public import GaussianTilts.ChainShuffle
public import GaussianTilts.RecordPair

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! Weighted second moments before marginalizing the forward record.
The exponent is an additive bound over an interval of the path. -/

variable {Z W F G R T : Type} [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace R] [MeasurableSpace T]
  {P : Measure Z} {μ : Measure F} {Q : Measure W} {ν : Measure G}
  {S : Z → F → ℝ} {l : Z → ℝ} {a b : ℝ}

def square (S : Z → F → ℝ) (l : Z → ℝ) (p : Z × F) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-l p.1) * S p.1 p.2 ^ 2)

theorem square_meas (hS : Measurable (Function.uncurry S)) (hl : Measurable l) :
    Measurable (square S l) :=
  (((hl.comp measurable_fst).neg.exp).mul (hS.pow_const 2)).ennreal_ofReal

def Moment (P : Measure Z) (μ : Measure F) (S : Z → F → ℝ) (l : Z → ℝ) (a : ℝ) : Prop :=
  (∫⁻ p, square S l p ∂P.prod μ) ≤ ENNReal.ofReal (Real.exp a)

theorem Moment.mono (h : Moment P μ S l a) (hab : a ≤ b) : Moment P μ S l b :=
  le_trans h (ENNReal.ofReal_mono (Real.exp_le_exp.mpr hab))

theorem of_integral (hi : Integrable (fun p => Real.exp (-l p.1) * S p.1 p.2 ^ 2) (P.prod μ))
    (h : (∫ p, Real.exp (-l p.1) * S p.1 p.2 ^ 2 ∂P.prod μ) ≤ Real.exp a) :
    Moment P μ S l a := by
  rw [Moment, show square S l = fun p => ENNReal.ofReal
      (Real.exp (-l p.1) * S p.1 p.2 ^ 2) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  exact ENNReal.ofReal_mono h

theorem Moment.integral (h : Moment P μ S l a)
    (hS : Measurable (Function.uncurry S)) (hl : Measurable l) :
    Integrable (fun p => Real.exp (-l p.1) * S p.1 p.2 ^ 2) (P.prod μ) ∧
    (∫ p, Real.exp (-l p.1) * S p.1 p.2 ^ 2 ∂P.prod μ) ≤ Real.exp a := by
  have hp : ∀ᵐ p ∂P.prod μ, 0 ≤ Real.exp (-l p.1) * S p.1 p.2 ^ 2 :=
    Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hi : Integrable (fun p => Real.exp (-l p.1) * S p.1 p.2 ^ 2) (P.prod μ) :=
    ⟨(((hl.comp measurable_fst).neg.exp).mul (hS.pow_const 2)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hp).mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos a).le,
    ofReal_integral_eq_lintegral_ofReal hi hp]
  exact h

theorem Moment.scale (h : Moment P μ S l a) (hS : Measurable (Function.uncurry S))
    (hl : Measurable l) (b : ℝ) :
    Moment P μ (fun z u => Real.exp b * S z u) l (2*b+a) := by
  have he : square (fun z u => Real.exp b * S z u) l =
      fun p => ENNReal.ofReal (Real.exp (2*b)) * square S l p := by
    funext p
    rw [square,square,← ENNReal.ofReal_mul (Real.exp_pos _).le,two_mul, Real.exp_add]
    ring_nf
  rw [Moment,he,lintegral_const_mul _ (square_meas hS hl), Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right h _

/-- The conditional estimate on the second interval holds uniformly in the prefix.
Tonelli integrates the second interval first and charges its bound only once. -/
theorem Moment.seq [SFinite P] [SFinite μ] [SFinite Q] [SFinite ν]
    {V : Z → W → G → ℝ} {j : Z → W → ℝ}
    (h : Moment P μ S l a) (h' : ∀ z, Moment Q ν (V z) (j z) b)
    (hS : Measurable (Function.uncurry S)) (hl : Measurable l)
    (hV : Measurable (fun p : Z × W × G => V p.1 p.2.1 p.2.2))
    (hj : Measurable (Function.uncurry j)) :
    Moment (P.prod Q) (μ.prod ν) (fun z u => S z.1 u.1 * V z.1 z.2 u.2)
      (fun z => l z.1 + j z.1 z.2) (a+b) := by
  let H := square (fun z : Z × W => fun u : F × G => S z.1 u.1 * V z.1 z.2 u.2)
    (fun z => l z.1 + j z.1 z.2)
  have hm : Measurable H := square_meas
    ((hS.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (hV.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd))))
    ((hl.comp measurable_fst).add hj)
  have hs (p : Z × F) (q : W × G) :
      H (Chain.shuffle (p,q)) = square S l p * square (V p.1) (j p.1) q := by
    dsimp [H,Chain.shuffle,square]
    rw [← ENNReal.ofReal_mul (by positivity),neg_add,Real.exp_add]
    ring_nf
  change (∫⁻ t, H t ∂(P.prod Q).prod (μ.prod ν)) ≤ _
  rw [← (Chain.shuffle_law P μ Q ν).lintegral_comp hm,
    lintegral_prod (fun p => H (Chain.shuffle p)) (hm.comp Chain.shuffle_meas).aemeasurable,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_trans (b := (∫⁻ p, square S l p * ENNReal.ofReal (Real.exp b) ∂P.prod μ)) ?_ ?_
  · refine lintegral_mono fun p => ?_
    simp_rw [hs]
    have hv := hV.comp ((measurable_const (a := p.1)).prodMk (measurable_id (α:=W × G)))
    have hk := hj.comp ((measurable_const (a := p.1)).prodMk (measurable_id (α:=W)))
    rw [lintegral_const_mul _ (square_meas (S := V p.1) (l := j p.1) hv hk)]
    exact mul_le_mul_right (h' p.1) _
  · rw [lintegral_mul_const _ (square_meas hS hl)]
    exact mul_le_mul_left h _

end GaussianTilts.PathMoment
