module

public import GaussianTilts.JointVisit

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {L a : ℝ} {f v : Space d → ℝ} {k : ℕ}

theorem mean_sq (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hv : BM v) :
    (∫ x, v x ∂μ)^2 ≤ second μ v := by
  let m := ∫ x, v x ∂μ
  have hi : Integrable (fun x => 2*m*v x - m^2) μ :=
    (((bm_const (2*m)).mul hv).sub (bm_const (m^2))).int _
  have ht := integral_mono hi (hv.sq.int _) (fun x => by nlinarith [sq_nonneg (v x-m)])
  rw [integral_sub (((bm_const _).mul hv).int _) (integrable_const _),integral_const_mul] at ht
  simp only [integral_const,probReal_univ,one_smul] at ht
  unfold second
  unfold m at ht
  linarith

theorem second_shift (μ : Measure (Space d)) [IsFiniteMeasure μ] (hv : BM v) (r : ℝ) :
    second μ (fun x => v x - r) = second μ v - 2*r*(∫ x, v x ∂μ) + μ.real univ*r^2 := by
  have hi := hv.sq.sub ((bm_const (2*r)).mul hv)
  rw [second,show (fun x => (v x - r)^2) = (fun x => (v x^2 - 2*r*v x) + r^2) by
    funext x; ring,integral_add (hi.int _) (integrable_const _),
    integral_sub (hv.sq.int _) (((bm_const _).mul hv).int _),integral_const_mul,
    integral_const,smul_eq_mul,second]

namespace Good

theorem second_combine (h : Good f L a k) (c : ℝ) (hv : BM v) :
    second (prior f a) (combine f a c v) ≤ c^2 + exp (logZ f-a)*second (target f) v := by
  have := prior_finite h.obs a
  rw [second,second,← h.combine_average (c^2) hv.sq]
  refine integral_mono ((combine_bm h.obs.1 a c hv).sq.int _) (combine_bm h.obs.1 a _ hv.sq |>.int _)
    (fun x => ?_)
  have hl : 0 ≤ label f a x := (fraction_pos _).le
  have hu : 0 ≤ 1-label f a x := sub_nonneg.mpr (fraction_lt_one _).le
  have hh := mul_nonneg (mul_nonneg hl hu) (sq_nonneg (c-v x))
  unfold combine
  linarith

theorem second_visit (h : Good f L a k) (hv : BM v) :
    start f L a k v ^ 2 + exp (logZ f-a)*second (target f) (visit f L a k v) ≤
      second (prior f a) (visit f L a k v) := by
  have := h.obs.probability
  have ht := h.visit_bm hv
  rw [second,second,prior,nu_integral (ht.sq.int _) (ht.sq.int _)]
  have he := mean_sq (gaussian d) ht
  rw [h.visit_gaussian hv] at he
  exact add_le_add_left he _

theorem rate (h : Good f L a k) : exp (-(k:ℝ) / mixTime L 1) ≤ 1/4 := by
  have hn : -(k:ℝ)/mixTime L 1 ≤ -log 8 := by
    rw [div_le_iff₀ (mixTime_pos _ _)]
    have hx := h.length
    linarith [mul_nonneg (mixTime_pos L 1).le (log_nonneg (by norm_num : (1:ℝ) ≤ 8))]
  refine (exp_le_exp.mpr hn).trans ?_
  rw [exp_neg,exp_log (by norm_num)]
  norm_num

theorem relax (h : Good f L a k) (hv : BM v)
    (he : (∫ x, v x ∂target f) = 0) :
    second (target f) (visit f L a k v) ≤ (1/4)*second (target f) v ∧
    (start f L a k v)^2 ≤ 4*second (target f) v := by
  let c := start f L a k v
  let m := exp (logZ f - a)
  have hm : 0 < m := exp_pos _
  let r := c / (1+m)
  have hr : r*(1+m) = c := div_mul_cancel₀ _ (by positivity)
  let w := combine f a c v
  have := prior_finite h.obs a
  have hp : (prior f a).real univ = 1+m := by
    simpa using prior_total h.obs a
  have hw : BM w := combine_bm h.obs.1 a _ hv
  have hw' : (∫ x, w x ∂prior f a) = c := by
    rw [show w = combine f a c v by rfl,h.combine_average _ hv,he,mul_zero,add_zero]
  have hh : (∫ x, w x-r ∂prior f a) = 0 := by
    rw [integral_sub (hw.int _) (integrable_const _),hw',integral_const,hp,smul_eq_mul]
    linarith
  have ht := walk_relaxation h.lip zero_le_one h.obs zero_le_one (abs_le.mp h.close).2
    (hw.sub (bm_const r)) hh k
  have hc := ht.trans (mul_le_mul_of_nonneg_right h.rate (second_nonneg _ _))
  rw [walk_sub h.lip h.obs _ hw (bm_const r),h.walk_const,
    second_shift _ (hw.walk h.lip h.obs _ _),second_shift _ hw,walk_stationary h.lip h.obs a hw,
    hw',hp] at hc
  have hx := h.second_visit hv
  have hy := h.second_combine c hv
  change c^2 + m * second (target f) (visit f L a k v) ≤ second (prior f a) (walk f L a w k) at hx
  change second (prior f a) w ≤ c^2 + m * second (target f) v at hy
  have hv₁ : 0 ≤ c^2-2*r*c+(1+m)*r^2 := by
    nlinarith [sq_nonneg (c-r),mul_nonneg hm.le (sq_nonneg r)]
  have hv₂ : m*c^2 = (1+m)*(c^2-2*r*c+(1+m)*r^2) := by
    linear_combination -(r*(1+m)-c)*hr
  constructor
  · apply le_of_mul_le_mul_left _ hm
    linarith
  · have ht' : c^2-2*r*c+(1+m)*r^2 ≤ m * second (target f) v := by
      linarith [mul_nonneg hm.le (second_nonneg (target f) (visit f L a k v)),
        mul_nonneg hm.le (second_nonneg (target f) v)]
    change c^2 ≤ _
    apply le_of_mul_le_mul_left _ hm
    rw [hv₂]
    refine (mul_le_mul_of_nonneg_left ht' (by positivity)).trans ?_
    have hmf : m ≤ 3 := h.factor_lt
    linarith [mul_le_mul_of_nonneg_right hmf (mul_nonneg hm.le (second_nonneg (target f) v))]

end Good

end GaussianTilts.Joint
