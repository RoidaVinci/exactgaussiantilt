module

public import GaussianTilts.LocalRows

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The scalar queries and their deterministic perturbation bounds. -/

variable {m d : ℕ} {β : Type*} {δ ξ h r : ℝ}
  {l l₀ : Space d → β → ℝ}

def difference (l : Space d → β → ℝ) (δ r : ℝ) (U : Space d) (v : β) (V : Space d) :=
  (l (U+r • V) v - l (U-r • V) v)/(2*δ*r)

def response (l : Space d → β → ℝ) (δ h : ℝ) (U : Space d) (v : β)
    (V : MatrixSample d m) (b : Fin m) :=
  difference l δ (h * Real.sqrt m) U v (V b)

def statistic (l : Space d → β → ℝ) (δ h : ℝ) (U : Space d) (v : β)
    (ε : Signs m) (V : MatrixSample d m) :=
  ∑ b, mode ε b * response l δ h U v V b

def signal (l : Space d → β → ℝ) (δ h t : ℝ) (U : Space d) (v : β)
    (V : MatrixSample d m) (b : Fin m) :=
  t * response l δ h U v V b / Real.sqrt m

def trialSignal (l : Space d → β → ℝ) (δ h t : ℝ) (x : BiasData d m β) :=
  signal l δ h t (Real.cos h • x.1) x.2.1 x.2.2

theorem difference_odd (l : Space d → β → ℝ) (δ r : ℝ) (U : Space d) (v : β) (V : Space d) :
    difference l δ r U v (-V) = -difference l δ r U v V := by
  rw [difference, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, difference,
    ← neg_div, neg_sub]

theorem statistic_odd (l : Space d → β → ℝ) (δ h : ℝ) (U : Space d) (v : β)
    (ε : Signs m) (V : MatrixSample d m) :
    statistic l δ h U v ε (-V) = -statistic l δ h U v ε V := by
  simp only [statistic, response, PiLp.neg_apply, difference_odd, mul_neg, Finset.sum_neg_distrib]

theorem signal_linear (l : Space d → β → ℝ) (δ h t : ℝ) (U : Space d) (v : β)
    (ε : Signs m) (V : MatrixSample d m) :
    (∑ b, sign (ε b) * signal l δ h t U v V b) = t*statistic l δ h U v ε V := by
  simp only [statistic, signal, mode, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [MeasurableSpace β] {Ω : Type*} [MeasurableSpace Ω]

theorem difference_measurable (hl : Measurable (Function.uncurry l)) (δ r : ℝ)
    {U : Ω → Space d} {v : Ω → β} {V : Ω → Space d}
    (hU : Measurable U) (hv : Measurable v) (hV : Measurable V) :
    Measurable (fun x => difference l δ r (U x) (v x) (V x)) := by
  have ha := hl.comp ((hU.add (hV.const_smul r)).prodMk hv)
  have hb := hl.comp ((hU.sub (hV.const_smul r)).prodMk hv)
  exact (ha.sub hb).div_const _

theorem response_measurable (hl : Measurable (Function.uncurry l)) (δ h : ℝ)
    {U : Ω → Space d} {v : Ω → β} {V : Ω → MatrixSample d m}
    (hU : Measurable U) (hv : Measurable v) (hV : Measurable V) (b : Fin m) :
    Measurable (fun x => response l δ h (U x) (v x) (V x) b) :=
  difference_measurable hl _ _ hU hv ((PiLp.continuous_apply _ _ b).measurable.comp hV)

theorem statistic_measurable (hl : Measurable (Function.uncurry l)) (δ h : ℝ)
    {U : Ω → Space d} {v : Ω → β} {ε : Ω → Signs m} {V : Ω → MatrixSample d m}
    (hU : Measurable U) (hv : Measurable v) (hε : Measurable ε) (hV : Measurable V) :
    Measurable (fun x => statistic l δ h (U x) (v x) (ε x) (V x)) := by
  refine Finset.measurable_fun_sum _ (fun b _ => ?_)
  exact ((show Measurable (fun s : Signs m => mode s b) from Measurable.of_discrete).comp hε).mul
    (response_measurable hl δ h hU hv hV b)

theorem signal_measurable (hl : Measurable (Function.uncurry l)) (δ h t : ℝ)
    {U : Ω → Space d} {v : Ω → β} {V : Ω → MatrixSample d m}
    (hU : Measurable U) (hv : Measurable v) (hV : Measurable V) :
    Measurable (fun x => signal l δ h t (U x) (v x) (V x)) :=
  Measurable.of_eval fun b =>
    ((response_measurable hl δ h hU hv hV b).const_mul _).div_const _

theorem trialSignal_measurable (hl : Measurable (Function.uncurry l)) (δ h t : ℝ) :
    Measurable (trialSignal (m := m) l δ h t) :=
  signal_measurable hl _ _ _ (measurable_fst.const_smul (Real.cos h)) measurable_snd.fst
    measurable_snd.snd

namespace Regular
variable {ν : Measure β} (H : Regular ν l l₀ δ ξ)
include H

theorem difference_lip (hr : 0 < r) (U : Space d) (v : β) :
    LipschitzWith 1 (difference l₀ δ r U v) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hd := H.δpos
  have ha := H.ideal_lip (U + r • x) (U + r • y) v
  have hb := H.ideal_lip (U - r • x) (U - r • y) v
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr] at ha
  rw [dist_sub_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr] at hb
  rw [Real.dist_eq, difference, difference, ← sub_div, abs_div,
    abs_of_pos (show 0 < 2*δ*r by positivity), div_le_iff₀ (by positivity), NNReal.coe_one, one_mul]
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem statistic_lip (hh : 0 < h) (U : Space d) (v : β) (ε : Signs m) (hm : 0 < m) :
    LipschitzWith 1 (statistic l₀ δ h U v ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, statistic, statistic,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs, PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mode_unit hm, one_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have ht := (H.difference_lip (show 0 < h*Real.sqrt m by positivity) U v).dist_le_mul (x i) (y i)
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at ht
  exact sq_le_sq.mpr (ht.trans (le_abs_self _))

theorem test_lip (hh : 0 < h) (U w : Space d) (v : β) (ε : Signs m) (hm : 0 < m) :
    LipschitzWith 1 (fun G => statistic l₀ δ h U v ε (reconstruct (mode ε) G w)) := by
  simpa only [one_mul, Function.comp_def] using
    (H.statistic_lip hh U v ε hm).comp (reconstruction_contraction (mode_unit hm ε) w)

theorem difference_error (hr : 0 < r) (U : Space d) (v : β) (V : Space d) :
    |difference l δ r U v V - difference l₀ δ r U v V| ≤ ξ/(δ*r) := by
  have hd := H.δpos
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp (H.error (U+r•V) v)
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp (H.error (U-r•V) v)
  rw [difference, difference, ← sub_div, abs_div, abs_of_pos (show 0 < 2*δ*r by positivity),
    div_le_iff₀ (by positivity), show ξ/(δ*r) * (2*δ*r) = 2*ξ by field_simp]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sum_error (hh : 0 < h) (U : Space d) (v : β) (V : MatrixSample d m)
    (hm : 0 < m) :
    (∑ b, |response l δ h U v V b - response l₀ δ h U v V b| / Real.sqrt m) ≤ ξ/(δ*h) := by
  calc
    _ ≤ ∑ _b : Fin m, ξ / (δ*(h*Real.sqrt m)) / Real.sqrt m :=
      Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
        (H.difference_error (by positivity) _ _ _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_div,
        mul_assoc δ, mul_assoc h, ← sq, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hδ := H.δpos
      field_simp

theorem statistic_error (hh : 0 < h) (U : Space d) (v : β) (ε : Signs m)
    (V : MatrixSample d m) (hm : 0 < m) :
    |statistic l δ h U v ε V - statistic l₀ δ h U v ε V| ≤ ξ/(δ*h) := by
  rw [statistic, statistic, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [← mul_sub, abs_mul, mode, abs_div, abs_sign, abs_of_nonneg (Real.sqrt_nonneg m)]
  simp only [div_mul_eq_mul_div, one_mul]
  exact H.sum_error hh U v V hm

theorem signal_error (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) (U : Space d) (v : β) (ε : Signs m)
    (V : MatrixSample d m) (hm : 0 < m) :
    |Real.log (density (signal l δ h t U v V) ε) -
      Real.log (density (signal l₀ δ h t U v V) ε)| ≤ 2*t*(ξ/(δ*h)) := by
  refine (log_density_lip _ _ _).trans ?_
  simp only [signal, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_nonneg ht,
    abs_of_nonneg (Real.sqrt_nonneg m), mul_div_assoc, ← Finset.mul_sum]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (H.sum_error hh U v V hm) (by positivity)

end Regular
end GaussianTilts.Local
