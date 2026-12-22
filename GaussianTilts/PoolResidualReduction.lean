module

public import GaussianTilts.PoolResidualAverage

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

open Allocation (Slot iid)

def cost (a b : ℝ) := max (a/b - exp 4.25) 0

theorem cost_m : Measurable (Function.uncurry cost) :=
  ((measurable_fst.div measurable_snd).sub measurable_const).max measurable_const

theorem cost_numerator {b : ℝ} (_hb : 0 < b) :
    ConvexOn ℝ (Ioi 0) (fun a => cost a b) := by
  have h : ConvexOn ℝ (Ioi 0) (fun a => a/b - exp 4.25) := by
    refine ⟨convex_Ioi _,fun x _ y _ s t _ _ he => ?_⟩
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination (exp 4.25)*he
  exact h.sup (convexOn_const 0 (convex_Ioi _))

theorem cost_denominator {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Ioi 0) (cost a) := by
  have hs {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
      ((a/y-exp 4.25) - (a/x-exp 4.25))/(y-x) = -(a/y/x) := by
    have hy := hx.trans hxy
    have hd := sub_pos.mpr hxy
    field_simp
    ring
  have h : ConvexOn ℝ (Ioi 0) (fun b => a/b - exp 4.25) := by
    refine convexOn_of_slope_mono_adjacent (convex_Ioi _) fun {x y z} hx _hz hxy hyz => ?_
    have hy := lt_trans hx hxy
    rw [hs hx hxy,hs hy hyz,neg_le_neg_iff]
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left ha.le hy hyz.le)
      hy.le).trans (div_le_div_of_nonneg_left (div_nonneg ha.le hy.le) hx hxy.le)
  exact h.sup (convexOn_const 0 (convex_Ioi _))

def payoff (u : ℝ) := ENNReal.ofReal (max (exp u - exp 4.25) 0)
theorem payoff_m : Measurable payoff :=
  ((measurable_exp.sub measurable_const).max measurable_const).ennreal_ofReal

def center (n : ℕ) (z : Slot n → ℝ) := log (avg n exp z)

theorem center_m (n : ℕ) : Measurable (center n) := (avg_m _ measurable_exp).log

theorem ratio (f : E d → ℝ) (z : Pool d) :
    residual f z = cost (exp (f z.1)) (avg 4 (fun x => exp (f x)) z.2) := by
  change max (exp (f z.1 - log (Weights.den f z.2)) - exp 4.25) 0 = _
  rw [exp_sub,exp_log (Weights.den_pos _ _)]
  rfl

theorem payoff_eq (n : ℕ) (t c : ℝ) (z : Slot n → ℝ) :
    ENNReal.ofReal (cost (exp (t+c)) (avg n (fun x => exp (x+c)) z)) =
      payoff (t-center n z) := by
  have he : avg n (fun x => exp (x+c)) z = avg n exp z * exp c := by
    simp only [avg,exp_add,Finset.expect_mul]
  rw [cost,payoff,center,exp_sub,exp_log (avg_pos n exp_pos z),exp_add,he,
    mul_div_mul_right _ _ (exp_pos c).ne']

def call (v : ℝ) := ∫⁻ t, payoff (t-v) ∂seedLaw

theorem call_m : Measurable call :=
  (payoff_m.comp (measurable_snd.sub measurable_fst)).lintegral_prod_right'

theorem reduction (rearrange : Ehrhard) (hl : Lip 1 f) :
    (∫⁻ z, ENNReal.ofReal (residual f z) ∂poolLaw d) ≤
    ∫⁻ z, call (center 4 z) ∂iid seedLaw 4 := by
  have hf := ((lip_iff zero_le_one).mp hl).measurable
  obtain ⟨c,hc⟩ := domination rearrange hl
  have hv : Measurable (fun t : ℝ => exp (t+c)) :=
    (measurable_id'.add_const _).exp
  have hd := averages hc hf.exp hv (fun _ => exp_pos _) (fun _ => exp_pos _) 4
  have hm : Measurable (fun z => ENNReal.ofReal (residual f z)) :=
    (((H_meas hf).exp.sub measurable_const).max measurable_const).ennreal_ofReal
  rw [poolLaw,lintegral_prod _ hm.aemeasurable]
  simp_rw [ratio]
  refine (separate hc hd hf.exp hv (avg_m 4 hv)
    (fun _ => exp_pos _) (avg_pos 4 fun _ => exp_pos _) (G:=cost) cost_m
    (fun _ _ _ _ => le_max_right _ _) (fun _ hb => cost_numerator hb)
    (fun _ ha => cost_denominator ha)).trans_eq ?_
  simp_rw [payoff_eq]
  exact lintegral_lintegral_swap
    (payoff_m.comp (measurable_fst.sub ((center_m 4).comp measurable_snd))).aemeasurable

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
