module

public import GaussianTilts.StepForward

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ}
variable {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ} [IsProbabilityMeasure ν]
variable {C : ℝ} {V : Space d → Υ → ℝ}

def logConst := 1 + meanConst + 2 * ((64:ℝ)^2 * (Nat.factorial 2 : ℝ))

theorem logConst_pos : 0 < logConst := by
  have := meanConst_pos
  unfold logConst
  positivity

theorem lower_on_success {H : Ω → ℝ} {a b : ℝ} {E : Set Ω} (hi : Integrable H μ)
    (he : MeasurableSet E)
    (h₁ : ∀ u, u ∉ E → a ≤ H u) (h₂ : ∀ u, a-b ≤ H u) :
    a - μ.real E*b ≤ ∫ u, H u ∂μ := by
  have hj := (integrable_const (μ := μ) b).indicator he
  have hle (u : Ω) : a - E.indicator (fun _ => b) u ≤ H u := by
    by_cases hu : u ∈ E
    · rw [Set.indicator_of_mem hu]
      exact h₂ u
    rw [Set.indicator_of_notMem hu,sub_zero]
    exact h₁ u hu
  have h := integral_mono ((integrable_const a).sub hj) hi hle
  rw [integral_sub' (integrable_const _) hj,integral_indicator_const _ he,smul_eq_mul,
    integral_const,probReal_univ,one_smul] at h
  exact h

theorem bad_quarter (hn : 24 ≤ n) : Real.exp (-(n^2)) ≤ 1/4 := by
  rw [Real.exp_neg,inv_eq_one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by nlinarith [Real.add_one_le_exp (n^2)])

namespace Sensor
variable (p : Sensor d Ω)

omit [IsProbabilityMeasure ν] in
theorem log_score_ge_avg (hv : Extra ν C n g V) (t : Batch d Ω m) (v : Υ) :
    Real.log (p.A (t none)) - (p.avg t - 1) ≤ Real.log (p.score n V t v) := by
  refine le_trans ?_ (Real.log_le_log (p.R_pos t) (p.score_ge hv t v))
  rw [R, Real.log_div (p.A_pos _).ne' (p.avg_pos _).ne']
  exact sub_le_sub_left (Real.log_le_sub_one_of_pos (p.avg_pos _)) _

theorem log_slot_central (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) (hv : Extra ν C n g V) (x : Space d) (u : Ω) :
    Real.log (p.A (x,u)) - meanConst/n^2 ≤
      ∫ t, Real.log (p.forward n V x (u,t)) ∂(restLaw d μ m).prod ν := by
  let a := Real.log (p.A (x,u))
  have hi : Integrable (fun t => p.avg (attach (x,u) t) - 1) (restLaw d μ m) :=
    ((p.avg_attach_mem (x,u) _).sub (memLp_const 1)).integrable (by norm_num)
  have hj := hi.comp_fst ν
  have hb := integral_mono ((integrable_const a).sub hj)
    (p.log_int_slot μ m hv x u) (fun t => p.log_score_ge_avg hv (attach (x,u) t.1) t.2)
  rw [integral_sub' (integrable_const _) hj,integral_const,
    integral_fun_fst (fun t => p.avg (attach (x,u) t) - 1),
    probReal_univ,probReal_univ,one_smul,one_smul] at hb
  exact (sub_le_sub_left (avg_bias hg hn h hm (x,u)) a).trans hb

theorem log_small (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) (hv : Extra ν C n g V) (x : Space d) (hx : g x ≤ 1) :
    g x - logConst/n^2 ≤ ∫ t, Real.log (p.forward n V x t) ∂tapeLaw d μ m ν := by
  let a := g x - 1/n^2 - meanConst/n^2
  let H (u : Ω) := ∫ t, Real.log (p.forward n V x (u,t)) ∂(restLaw d μ m).prod ν
  have h₁ (u) (hu : u ∉ p.bad n g x) : a ≤ H u := by
    have h' : |p.estimate (x,u) - g x| ≤ 1/n^2 := not_lt.mp hu
    have hA : g x - 1/n^2 ≤ Real.log (p.A (x,u)) := by
      rw [A,Real.log_exp,clip]
      exact le_min ((show g x - 1/n^2 ≤ p.estimate (x,u) from by
        linarith [(abs_le.mp h').1]).trans (le_max_left _ _))
        ((sub_le_self _ (by positivity)).trans hx)
    exact (sub_le_sub_right hA (meanConst/n^2)).trans (p.log_slot_central hg hn h hm hv x u)
  have h₂ (u) : a-2 ≤ H u := by
    refine le_trans ?_ (p.log_slot_central hg hn h hm hv x u)
    rw [A,Real.log_exp]
    unfold a
    linarith [(clip_mem (p.estimate (x,u))).1,show 0 ≤ 1/n^2 by positivity]
  have hi := p.log_int μ m hv x
  rw [integral_prod _ hi]
  refine le_trans ?_ (lower_on_success (H := H) hi.integral_prod_left
    (p.bad_meas n g x) h₁ h₂)
  have h₃ := (h x).trans ((pilot_rate hn).trans (tail_poly hg.pos 2))
  unfold logConst a
  rw [add_div,add_div,mul_div_assoc]
  linarith

theorem log_slot_requested (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (hv : Extra ν C n g V) (x : Space d) (u : Ω) (hu : (x,u) ∈ p.request) :
    Real.sqrt n * (g x - 1/2) - C ≤
      ∫ t, Real.log (p.forward n V x (u,t)) ∂(restLaw d μ m).prod ν := by
  have hi := (hv.log_int x).comp_snd (restLaw d μ m)
  have hj : Integrable (fun t : Rest d Ω m × Υ => -Real.sqrt n/2 + Real.log (V x t.2))
      ((restLaw d μ m).prod ν) := (integrable_const _).add hi
  have hle (t : Rest d Ω m × Υ) :
      -Real.sqrt n/2 + Real.log (V x t.2) ≤ Real.log (p.forward n V x (u,t)) := by
    have hf : p.flag (x,u) = 1 := Set.indicator_of_mem hu _
    have hk : kappa n * V x t.2 ≤ p.forward n V x (u,t) := by
      simp only [forward,score,attach_first,hf,mul_one]
      exact le_add_of_nonneg_left (p.R_pos _).le
    have hl := Real.log_le_log (mul_pos (kappa_pos n) (hv.pos x t.2)) hk
    rwa [Real.log_mul (kappa_pos _).ne' (hv.pos _ _).ne', kappa,Real.log_exp] at hl
  refine le_trans ?_ (integral_mono hj (p.log_int_slot μ m hv x u) hle)
  rw [integral_add (integrable_const _) hi,integral_const,
    integral_fun_snd (fun v => Real.log (V x v)),probReal_univ,probReal_univ,one_smul,one_smul]
  linarith [hv.log_lower x]

end Sensor
end Step
end GaussianTilts
