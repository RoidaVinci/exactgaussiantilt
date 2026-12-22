module

public import GaussianTilts.PoolResidualSplit

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

open Allocation (Slot iid)

def debit : ℕ → ℝ
  | 0 => 1
  | n+1 => bound (2*(2:ℝ)^n) * (debit n)^2

theorem debit_pos (n : ℕ) : 0 < debit n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (bound_pos (by positivity)) (by positivity)

/-- Dyadic contraction of all the anchors, using a fresh orthogonal change
of variables for each pair. The assertion quantified in the test function
lets us use the second half of a block conditionally on the first half. -/
theorem tree (n : ℕ) {ψ : ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (hm : Measurable ψ) (h : Dominates (2^n) ψ B) :
    (∫⁻ z, ψ (center n z) ∂iid seedLaw n) ≤ B * ENNReal.ofReal (debit n) := by
  induction n generalizing ψ B with
  | zero =>
    have he : (∫⁻ z, ψ (center 0 z) ∂iid seedLaw 0) = ∫⁻ t, ψ t ∂seedLaw := by
      refine (base seedLaw measurable_exp (hm.comp measurable_log)).trans ?_
      simp
    rw [he,debit,ENNReal.ofReal_one,mul_one]
    simpa [factor] using h 0
  | succ n ih =>
    let s := (2:ℝ)^n
    have hs : 0 < s := by unfold s; positivity
    rw [pow_succ',show (2:ℝ)^n = s from rfl] at h
    let K := B * ENNReal.ofReal (bound (2*s))
    let G := fun u => ∫⁻ y, ψ (join u (center n y)) ∂iid seedLaw n
    have hG : Measurable G :=
      (hm.comp (join_m.comp (measurable_fst.prodMk
        ((center_m n).comp measurable_snd)))).lintegral_prod_right'
    have h' : Dominates s G (K * ENNReal.ofReal (debit n)) := by
      intro a
      let g := fun v => ∫⁻ x, ψ (join (a+x/√s) v) ∂seedLaw
      have hg : Measurable g := (hm.comp (join_m.comp
        ((measurable_const.add (measurable_snd.div_const _)).prodMk measurable_fst))).lintegral_prod_right'
      have hs' : (∫⁻ x, G (a+x/√s) ∂seedLaw) =
          ∫⁻ y, g (center n y) ∂iid seedLaw n :=
        lintegral_lintegral_swap (hm.comp (join_m.comp
          ((measurable_const.add (measurable_fst.div_const _)).prodMk
            ((center_m n).comp measurable_snd)))).aemeasurable
      rw [hs',mul_right_comm]
      exact ih hg (split_conditional hs hm h a)
    rw [center_combine _ hm]
    refine (ih hG h').trans_eq ?_
    rw [debit,ENNReal.ofReal_mul (bound_pos (by positivity)).le,
      ENNReal.ofReal_pow (debit_pos n).le,pow_two]
    simp only [K,s,mul_assoc]

theorem debit_bound : debit 4 ≤ 0.187 := by
  have hr : (√(1+rate))⁻¹ ≤ 0.87812 := by
    rw [← one_div,div_le_iff₀ (by norm_num [rate] : 0 < √(1+rate))]
    have hs : 1.1388 ≤ √(1+rate) := by
      rw [le_sqrt (by norm_num) (by norm_num [rate])]
      norm_num [rate]
    linarith
  have h (s : ℝ) : bound s ≤ 0.87812 + rate/(12*s)*((3+9*weight s)/(1+3*weight s)^2) :=
    add_le_add hr le_rfl
  have hc (n : ℕ) {b c : ℝ} (hb : debit n ≤ b)
      (hc : 0.87812 + rate/(12*(2*2^n))*((3+9*weight (2*2^n))/(1+3*weight (2*2^n))^2) ≤ c) :
      debit (n+1) ≤ c*b^2 := by
    rw [debit]
    exact mul_le_mul ((h _).trans hc)
      (pow_le_pow_left₀ (debit_pos n).le hb _) (sq_nonneg _)
      ((bound_pos (by positivity)).le.trans ((h _).trans hc))
  have h₁ := hc 0 (show debit 0 ≤ 1 from le_rfl)
    (c:=0.90002) (by norm_num [weight,rate])
  have h₂ := hc 1 h₁ (c:=0.88995) (by norm_num [weight,rate])
  have h₃ := hc 2 h₂ (c:=0.88428) (by norm_num [weight,rate])
  have h₄ := hc 3 h₃ (c:=0.88127) (by norm_num [weight,rate])
  exact h₄.trans (by norm_num)

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
