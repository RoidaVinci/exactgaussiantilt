module

public import GaussianTilts.JointChain
public import GaussianTilts.MissStrip

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {L a : ℝ} {f v : Space d → ℝ} {k : ℕ}

namespace Good

theorem factor_lt (h : Good f L a k) : exp (logZ f - a) ≤ 3 :=
  (exp_le_exp.mpr (abs_le.mp h.close).2).trans Miss.exp_one_le_three

theorem prob_lower (h : Good f L a k) : 1/8 ≤ labelProbability f L a k := by
  have hh := label_refined h.lip zero_le_one h.obs zero_le_one (abs_le.mp h.close).2
    (δ := 1/8) (by norm_num) (by norm_num; exact h.length)
  have hg : fraction 1 ≤ 3/4 := by
    rw [fraction,div_le_iff₀ (by positivity)]
    linarith [Miss.exp_one_le_three]
  have hm := fraction_mono (abs_le.mp h.close).1
  rw [fraction_neg] at hm
  linarith [(abs_le.mp hh).1]

theorem prob_pos (h : Good f L a k) : 0 < labelProbability f L a k := by
  linarith [h.prob_lower]

theorem transition_affine (h : Good f L a k) (c : ℝ) (hv : BM v) :
    transition f L a k c v = fun x =>
      c - (c*walk f L a (label f a) k x - transition f L a k 0 v x) := by
  have hi : (fun x => label f a x * (c-v x)) =
      (fun x => c * label f a x - combine f a 0 v x) := by
    funext x
    rw [combine]
    ring
  have hb := label_bm h.obs.1 a
  have hc := (bm_const c).mul hb
  change walk f L a (fun x => c-label f a x*(c-v x)) k = _
  rw [walk_const_sub h.lip h.obs a c (hb.mul ((bm_const c).sub hv)),hi,
    walk_sub h.lip h.obs a hc (combine_bm h.obs.1 a 0 hv),walk_mul]
  rfl

theorem transition_average (h : Good f L a k) (c : ℝ) (hv : BM v) :
    (∫ x, transition f L a k c v x ∂gaussian d) =
      c - (c*labelProbability f L a k - ∫ x, transition f L a k 0 v x ∂gaussian d) := by
  have hl := (label_bm h.obs.1 a).walk h.lip h.obs a k
  have hb := h.transition_bm 0 hv
  rw [h.transition_affine c hv,integral_sub (integrable_const _)
    ((((bm_const c).mul hl).sub hb).int _),integral_sub (((bm_const c).mul hl).int _) (hb.int _),
    integral_const_mul,labelProbability]
  simp

theorem visit_gaussian (h : Good f L a k) (hv : BM v) :
    (∫ x, visit f L a k v x ∂gaussian d) = start f L a k v := by
  rw [visit,h.transition_average _ hv,start,div_mul_cancel₀ _ h.prob_pos.ne',sub_self,sub_zero]

theorem visit_target (h : Good f L a k) (hv : BM v) :
    (∫ x, visit f L a k v x ∂target f) = ∫ x, v x ∂target f := by
  have := h.obs.probability
  have hu := h.visit_bm hv
  have he : (∫ x, visit f L a k v x ∂prior f a) =
      start f L a k v + exp (logZ f-a) * ∫ x, v x ∂target f :=
    (walk_stationary h.lip h.obs a (combine_bm h.obs.1 a _ hv) k).trans (h.combine_average _ hv)
  rw [prior,nu_integral (hu.int _) (hu.int _),h.visit_gaussian hv] at he
  exact mul_left_cancel₀ (exp_pos _).ne' (add_left_cancel he)

theorem prob_upper (h : Good f L a k) : labelProbability f L a k ≤ 1 :=
  (label_upper h.lip h.obs a k).trans (fraction_lt_one _).le

theorem walk_const (h : Good f L a k) (c : ℝ) :
    walk f L a (fun _ => c) k = fun _ => c := by
  exact Function.iterate_fixed (step_const h.lip h.obs a c) k

theorem walk_bound (h : Good f L a k) (hv : BM v)
    (hv' : ∀ x, |v x| ≤ 1) (x : Space d) : |walk f L a v k x| ≤ 1 := by
  have hl := walk_mono h.lip h.obs a (bm_const (-1)) hv (fun z => (abs_le.mp (hv' z)).1) k x
  have hr := walk_mono h.lip h.obs a hv (bm_const 1) (fun z => (abs_le.mp (hv' z)).2) k x
  rw [h.walk_const] at hl hr
  exact abs_le.mpr ⟨hl,hr⟩

theorem start_bound (h : Good f L a k) (hv : BM v) (hv' : ∀ x, |v x| ≤ 1) :
    |start f L a k v| ≤ 1 := by
  have hh : ∀ x, |combine f a 0 v x| ≤ label f a x := by
    intro x
    rw [combine_alt,mul_zero,add_zero,abs_mul,abs_of_pos (show 0 < label f a x from fraction_pos _)]
    exact mul_le_of_le_one_right (fraction_pos _).le (hv' _)
  have ht : ∀ x, |transition f L a k 0 v x| ≤ walk f L a (label f a) k x := by
    have hu := combine_bm h.obs.1 a 0 hv
    have hl := label_bm h.obs.1 a
    intro x
    refine abs_le.mpr ⟨?_,walk_mono h.lip h.obs a hu hl (fun z => (abs_le.mp (hh z)).2) k x⟩
    have he := walk_mono h.lip h.obs a ((bm_const 0).sub hl) hu
      (fun z => by simpa only [zero_sub] using (abs_le.mp (hh z)).1) k x
    rw [walk_const_sub h.lip h.obs a 0 hl] at he
    simp only [zero_sub] at he
    exact he
  rw [start,abs_div,abs_of_pos h.prob_pos,div_le_iff₀ h.prob_pos,one_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono ((h.transition_bm 0 hv).int _).abs
    (((label_bm h.obs.1 a).walk h.lip h.obs a k).int _) ht)

theorem visit_bound (h : Good f L a k) (hv : BM v) (hv' : ∀ x, |v x| ≤ 1) :
    ∀ x, |visit f L a k v x| ≤ 1 := by
  apply h.walk_bound (combine_bm h.obs.1 _ _ hv)
  intro x
  rw [combine_alt]
  have h₁ : 0 ≤ label f a x := (fraction_pos _).le
  have h₂ : 0 ≤ 1-label f a x := sub_nonneg.mpr (fraction_lt_one _).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
  linarith [mul_le_of_le_one_right h₁ (hv' x),mul_le_of_le_one_right h₂ (h.start_bound hv hv')]

end Good

end GaussianTilts.Joint
