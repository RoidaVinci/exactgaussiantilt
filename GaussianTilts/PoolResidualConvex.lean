module

public import GaussianTilts.PoolTarget
public import GaussianTilts.Additional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

/-! A single-crossing comparison for positive random variables. All
nonnegative convex tests are allowed, including tests unbounded at zero. -/

theorem support (hφ : ConvexOn ℝ (Ioi 0) φ) {a : ℝ} (ha : 0 < a) :
    ∃ m : ℝ, ∀ x > 0, φ a - m*a ≤ φ x - m*x := by
  let slope := fun t : ℝ => (φ t - φ a)/(t-a)
  let D := slope '' Ioo 0 a
  have hn : D.Nonempty := (nonempty_Ioo.mpr ha).image slope
  have hb (x : ℝ) (hx : a < x) : slope x ∈ upperBounds D := by
    rintro _ ⟨y,hy,rfl⟩
    exact hφ.secant_mono ha hy.1 (ha.trans hx) hy.2.ne hx.ne' (hy.2.trans hx).le
  have hd : BddAbove D :=
    ⟨_,hb (a+1) (by linarith)⟩
  refine ⟨sSup D,fun x hx => ?_⟩
  rcases lt_trichotomy x a with h|rfl|h
  · have he : (φ x - φ a)/(x-a) ≤ sSup D := le_csSup hd ⟨x,⟨hx,h⟩,rfl⟩
    linarith [(div_le_iff_of_neg (sub_neg.mpr h)).mp he]
  · exact le_rfl
  · have he : sSup D ≤ (φ x - φ a)/(x-a) := csSup_le hn (hb x h)
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp he]

theorem pointwise (hφ : ConvexOn ℝ (Ioi 0) φ) {a : ℝ} (ha : 0 < a) :
    ∃ j k : ℝ, 0 ≤ j ∧ 0 ≤ k ∧ ∀ x y : ℝ, 0 < y → x ∈ uIcc a y →
      φ x + j*x + k*y ≤ φ y + j*y + k*x := by
  obtain ⟨m,hm⟩ := support hφ ha
  have hs : ConcaveOn ℝ (Ioi 0) (fun x => m*x) := by
    refine ⟨convex_Ioi _,fun _ _ _ _ _ _ _ _ _ => ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨max (-m) 0,max m 0,le_max_right _ _,le_max_right _ _,fun x y hy hxy => ?_⟩
  rw [← segment_eq_uIcc] at hxy
  have he := (hφ.sub hs).le_on_segment ha hy hxy
  simp only [Pi.sub_apply,max_eq_right (hm y hy)] at he
  rcases le_total m 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h]
    linarith
  · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h]
    linarith

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {U V : X → ℝ}

def Below (μ : Measure X) (U : X → ℝ) (ν : Measure Y) (V : Y → ℝ) :=
  ∀ φ : ℝ → ℝ, Measurable φ → (∀ t > 0, 0 ≤ φ t) → ConvexOn ℝ (Ioi 0) φ →
    (∫⁻ x, ENNReal.ofReal (φ (U x)) ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (φ (V y)) ∂ν

theorem transfer (hU : Integrable U μ) (hV : Integrable V μ)
    (hpos : ∀ x, 0 < U x) (hpos' : ∀ x, 0 < V x)
    (he : (∫ x, U x ∂μ) = ∫ x, V x ∂μ)
    {a : ℝ} (ha : 0 < a) (interval : ∀ x, U x ∈ uIcc a (V x)) :
    Below μ U μ V := by
  intro φ _hφ nφ cφ
  obtain ⟨j,k,hj,hk,h⟩ := pointwise cφ ha
  let L := fun x => j*U x + k*V x
  let R := fun x => j*V x + k*U x
  have hL : Integrable L μ := (hU.const_mul _).add (hV.const_mul _)
  have hR : Integrable R μ := (hV.const_mul _).add (hU.const_mul _)
  have hl (x : X) : 0 ≤ L x :=
    add_nonneg (mul_nonneg hj (hpos x).le) (mul_nonneg hk (hpos' x).le)
  have hr (x : X) : 0 ≤ R x :=
    add_nonneg (mul_nonneg hj (hpos' x).le) (mul_nonneg hk (hpos x).le)
  have he' : (∫ x, L x ∂μ) = ∫ x, R x ∂μ := by
    rw [show L = _ from rfl,integral_add (hU.const_mul _) (hV.const_mul _),
      integral_add (hV.const_mul _) (hU.const_mul _)]
    simp only [integral_const_mul,he]
  apply ENNReal.le_of_add_le_add_left (a:=ENNReal.ofReal (∫ x, L x ∂μ)) ENNReal.ofReal_ne_top
  conv_rhs => lhs; rw [he']
  rw [ofReal_integral_eq_lintegral_ofReal hL (Eventually.of_forall hl),
    ofReal_integral_eq_lintegral_ofReal hR (Eventually.of_forall hr),
    ← lintegral_add_left' hL.aemeasurable.ennreal_ofReal,
    ← lintegral_add_left' hR.aemeasurable.ennreal_ofReal]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_add (hl x) (nφ _ (hpos _)),
    ← ENNReal.ofReal_add (hr x) (nφ _ (hpos' _))]
  apply ENNReal.ofReal_mono
  unfold L R
  linarith [h _ _ (hpos' x) (interval x)]

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
