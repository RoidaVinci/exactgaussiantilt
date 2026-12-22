module

public import GaussianTilts.LocalTestBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! First estimate log ρ conditionally for every fixed sign vector. The
constant part of the score supplies a deterministic lower bound on log S. -/

variable {m d : ℕ} {β : Type*} {δ ξ h k t : ℝ} {l l₀ : Space d → β → ℝ}

theorem signFactor_le (x : ℝ) (s : Bool) : signFactor x s ≤ 2 := by
  rw [signFactor, div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq]
  cases s <;> simp only [sign_true, sign_false, one_mul, neg_one_mul] <;>
    linarith [Real.exp_pos x, Real.exp_pos (-x)]

theorem density_le (u : Fin m → ℝ) (ε : Signs m) : density u ε ≤ 2 ^ m := by
  have hi := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun b _ => (signFactor_pos (u b) (ε b)).le)
    (fun b _ => signFactor_le (u b) (ε b))
  simpa only [density, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hi

@[fun_prop] theorem measurable_density :
    Measurable (fun x : (Fin m → ℝ) × Signs m => density x.1 x.2) := by
  have hs : Measurable sign := measurable_of_countable _
  unfold density signFactor
  fun_prop

theorem score_bounds (hk : 0 < k) (u : Fin m → ℝ) (ε : Signs m) :
    k ≤ score k u ε ∧ score k u ε ≤ k * (1 + 2^m) := by
  rw [score]
  exact ⟨le_mul_of_one_le_right hk.le (le_add_of_nonneg_right (density_pos _ _).le),
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (density_le _ _)) hk.le⟩

theorem log_score_bounds (hk : 0 < k) (u : Fin m → ℝ) (ε : Signs m) :
    Real.log k ≤ Real.log (score k u ε) ∧ Real.log (score k u ε) ≤ Real.log (k*(1+2^m)) :=
  ⟨Real.log_le_log hk (score_bounds hk u ε).1,
    Real.log_le_log (score_pos hk u ε) (score_bounds hk u ε).2⟩

theorem log_score_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hk : 0 < k) {u : Ω → Fin m → ℝ} {ε : Ω → Signs m}
    (hu : Measurable u) (hε : Measurable ε) :
    Integrable (fun x => Real.log (score k (u x) (ε x))) μ :=
  integrable_of_le_of_le ((score_measurable k).comp (hu.prodMk hε)).log.aestronglyMeasurable
    (Eventually.of_forall (fun x => (log_score_bounds hk (u x) (ε x)).1))
    (Eventually.of_forall (fun x => (log_score_bounds hk (u x) (ε x)).2))
    (integrable_const _) (integrable_const _)

theorem signal_lower (l₀ : Space d → β → ℝ) (δ h t : ℝ) (U : Space d) (v : β)
    (ε : Signs m) (V : MatrixSample d m) :
    t*statistic l₀ δ h U v ε V - t^2/(2*m)*∑ b, (response l₀ δ h U v V b)^2 ≤
      Real.log (density (signal l₀ δ h t U v V) ε) := by
  rw [density_log, Finset.sum_sub_distrib, signal_linear, Finset.mul_sum]
  refine sub_le_sub_left (Finset.sum_le_sum (fun b _ => ?_)) _
  refine (log_cosh_le _).trans_eq ?_
  rw [signal, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  ring

variable [MeasurableSpace β] {ν : Measure β}

namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem response_square_sum (hh : 0 < h) (hm : 1 < m)
    (U w : Space d) (v : β) (ε : Signs m) :
    (∫ G, ∑ b, (response l₀ δ h U v (reconstruct (mode ε) G w) b)^2 ∂columnLaw d m) ≤
      (m:ℝ) * (1+(meanSlope l₀ δ h m U w v)^2/m) := by
  rw [integral_finsetSum _ (fun b _ => (H.response_memLp hh hm U w v ε b).integrable_sq)]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun b _ => H.response_square hh hm U w v ε b))

theorem signal_integral (hh : 0 < h) (hm : 1 < m) (ht : 0 ≤ t)
    (U w : Space d) (v : β) (ε : Signs m) :
    let logR := fun G => Real.log (density (signal l δ h t U v (reconstruct (mode ε) G w)) ε)
    Integrable logR (columnLaw d m) ∧
    t*meanSlope l₀ δ h m U w v - t^2/2*(1+(meanSlope l₀ δ h m U w v)^2/m) -
      2*t*(ξ/(δ*h)) ≤ ∫ G, logR G ∂columnLaw d m := by
  let V := fun G => reconstruct (mode ε) G w
  let T := fun G => statistic l₀ δ h U v ε (V G)
  let X := fun G => ∑ b, (response l₀ δ h U v (V G) b)^2
  let u := fun G => signal l δ h t U v (V G)
  let f := fun G => Real.log (density (u G) ε)
  have hV : Measurable V := (reconstruction_contraction (mode_unit hm.bot_lt ε) w).continuous.measurable
  have hu : Measurable u :=
    signal_measurable H.measurable _ _ _ measurable_const measurable_const hV
  have hf : Measurable f := (measurable_density.comp (hu.prodMk measurable_const)).log
  have hT : Integrable T (columnLaw d m) := by
    unfold T statistic
    exact integrable_finsetSum _ (fun b _ =>
      ((H.response_memLp hh hm U w v ε b).integrable (by norm_num)).const_mul _)
  have hX : Integrable X (columnLaw d m) := integrable_finsetSum _
    (fun b _ => (H.response_memLp hh hm U w v ε b).integrable_sq)
  let g := fun G => t*T G - t^2/(2*m)*X G - 2*t*(ξ/(δ*h))
  have hg : Integrable g (columnLaw d m) :=
    ((hT.const_mul _).sub (hX.const_mul _)).sub (integrable_const _)
  have he (G : MatrixSample d m) : g G ≤ f G := by
    have h₁ := signal_lower l₀ δ h t U v ε (V G)
    have h₂ := (abs_le.mp (H.signal_error hh ht U v ε (V G) hm.bot_lt)).1
    dsimp only [g, T, X, f, u]
    linarith
  have hI : Integrable f (columnLaw d m) := integrable_of_le_of_le hf.aestronglyMeasurable
    (Eventually.of_forall he) (Eventually.of_forall fun G =>
      Real.log_le_log (density_pos (u G) ε) (density_le _ _)) hg (integrable_const _)
  refine ⟨hI, le_trans ?_ (integral_mono hg hI he)⟩
  rw [show (∫ G, g G ∂columnLaw d m) =
      t*(∫ G, T G ∂columnLaw d m) - t^2/(2*m)*(∫ G, X G ∂columnLaw d m) - 2*t*(ξ/(δ*h)) by
    unfold g
    rw [integral_sub (f := fun G => t*T G - t^2/(2*m)*X G) ((hT.const_mul _).sub (hX.const_mul _)) (integrable_const _),
      integral_sub (f := fun G => t*T G) (hT.const_mul _) (hX.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]]
  unfold T V
  rw [H.statistic_mean hh hm]
  refine sub_le_sub_right (sub_le_sub_left ?_ _) _
  have hm' : 0 < (m:ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left (H.response_square_sum hh hm U w v ε)
    (by positivity : 0 ≤ t^2/(2*m))).trans_eq (by field_simp)

theorem score_integral (hh : 0 < h) (hm : 1 < m) (ht : 0 ≤ t) (hk : 0 < k)
    (U w : Space d) (v : β) (ε : Signs m) :
    Real.log k + (t*meanSlope l₀ δ h m U w v -
      t^2/2*(1+(meanSlope l₀ δ h m U w v)^2/m) - 2*t*(ξ/(δ*h))) ≤
      ∫ G, Real.log (score k (signal l δ h t U v (reconstruct (mode ε) G w)) ε)
        ∂columnLaw d m := by
  let u := fun G => signal l δ h t U v (reconstruct (mode ε) G w)
  have hu : Measurable u := signal_measurable H.measurable _ _ _ measurable_const measurable_const
    (reconstruction_contraction (mode_unit hm.bot_lt ε) w).continuous.measurable
  obtain ⟨hI,hb⟩ := H.signal_integral hh hm ht U w v ε
  refine le_trans (add_le_add le_rfl hb) ?_
  have h₁ := log_score_integrable (μ := columnLaw d m) hk hu
    (show Measurable (fun _ => ε) from measurable_const)
  have h₂ := integral_mono ((integrable_const (Real.log k)).add hI) h₁ (fun G => by
    dsimp only [Pi.add_apply, score]
    rw [Real.log_mul hk.ne' (by have := density_pos (u G) ε; positivity)]
    exact add_le_add le_rfl (Real.log_le_log (density_pos _ _)
      (le_add_of_nonneg_left zero_le_one)))
  simp only [Pi.add_apply] at h₂
  rw [integral_add (integrable_const _) hI, integral_const, probReal_univ, one_smul] at h₂
  exact h₂

end Regular
end GaussianTilts.Local
