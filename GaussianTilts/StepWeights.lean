module

public import GaussianTilts.StepLoss

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def biasConst := Real.exp 1 + lossRate * (64^2 * (Nat.factorial 2 : ℝ))
def squareConst := Real.exp 3 + lossRate * (64^4 * (Nat.factorial 4 : ℝ))

theorem biasConst_pos : 0 < biasConst := by
  have := lossRate_pos
  unfold biasConst
  positivity

theorem squareConst_pos : 0 < squareConst := by
  have := lossRate_pos
  unfold squareConst
  positivity

abbrev law (d : ℕ) (μ : Measure Ω) := (gaussian d).prod μ

theorem exp_le_loss (x : ℝ) :
    2 * Real.exp (1+|x|) ≤ lossScale * Real.exp (3*|x|) := by
  unfold lossScale
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by linarith [abs_nonneg x]))
    (Real.exp_pos _).le (by norm_num)

theorem exp_one_le_loss (x : ℝ) :
    Real.exp x ≤ lossScale * Real.exp (3*|x|) := by
  refine le_trans ?_ (exp_le_loss x)
  have := Real.exp_le_exp.mpr (show x ≤ 1+|x| by linarith [le_abs_self x])
  linarith [Real.exp_pos (1+|x|)]

namespace Sensor
variable {p : Sensor d Ω}

theorem bias (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g) :
    |(∫ z, p.A z ∂law d μ) - 1| ≤ biasConst/n^2 := by
  have H := loss (D := fun z => |p.A z - Real.exp (g z.1)|)
    (b := Real.exp 1 * (1/n^2)) hg hn h
    (p.A_meas.sub (hg.meas.comp measurable_fst).exp).abs (fun z => abs_nonneg _) (by positivity)
    (fun z => (p.A_far z (g z.1)).trans (exp_le_loss _))
    (fun _ _ hx hu => p.A_near hx hu)
  have hq : (∫ z : Slot d Ω, Real.exp (g z.1) ∂law d μ) = 1 := by
    rw [integral_fun_fst (fun x => Real.exp (g x)),hg.normalized,probReal_univ,one_smul]
  rw [← hq, ← integral_sub (p.A_integrable _) (hg.int.comp_fst μ)]
  refine (abs_integral_le_integral_abs).trans (H.2.trans ?_)
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (tail_poly hg.pos 2) lossRate_pos.le)).trans_eq ?_
  unfold biasConst
  ring

theorem sqFar (p : Sensor d Ω) (z : Slot d Ω) (x : ℝ) :
    Real.exp (-x) * (p.A z - Real.exp x)^2 ≤ lossScale * Real.exp (3*|x|) := by
  rw [← sq_abs (p.A z - _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (p.A_far z x) 2)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, mul_left_comm, ← Real.exp_add,
    lossScale, mul_assoc, ← Real.exp_add]
  norm_num only [show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [neg_le_abs x])) (by norm_num)

theorem sqNear (p : Sensor d Ω) {x : Space d} {u : Ω}
    (hx : |g x| ≤ 1/4) (hu : u ∉ p.bad n g x) :
    Real.exp (-(g x)) * (p.A (x,u) - Real.exp (g x))^2 ≤ Real.exp 3/n^4 := by
  rw [← sq_abs (p.A (x,u) - _)]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (p.A_near hx hu) 2
  have h₂ := Real.exp_le_exp.mpr (show -(g x) ≤ 1 by linarith [(abs_le.mp hx).1])
  refine (mul_le_mul h₂ h₁ (sq_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [show Real.exp 3 = Real.exp 1 * Real.exp 1 ^ 2 by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num]
  ring

def err (p : Sensor d Ω) (g : Space d → ℝ) (z : Slot d Ω) :=
  Real.exp (-g z.1) * (p.A z - Real.exp (g z.1))^2

theorem square (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g) :
    Integrable (p.err g) (law d μ) ∧
      (∫ z, p.err g z ∂law d μ) ≤ squareConst/n^4 := by
  have H := loss (D := p.err g) (b := Real.exp 3/n^4) hg hn h
    ((hg.meas.comp measurable_fst).neg.exp.mul
      ((p.A_meas.sub (hg.meas.comp measurable_fst).exp).pow_const _))
    (fun z => by unfold err; positivity) (by positivity)
    (fun z => p.sqFar z _) (fun _ _ hx hu => p.sqNear hx hu)
  refine ⟨H.1,H.2.trans ?_⟩
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (tail_poly hg.pos 4) lossRate_pos.le)).trans_eq ?_
  unfold squareConst
  ring

theorem trigger (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g) :
    (∫ z, p.flag z ∂law d μ) ≤ lossRate * Real.exp (-n/64) := by
  have H := loss (D := p.flag) (b := 0) hg hn h p.flag_meas p.flag_nonneg le_rfl
    (fun z => (p.flag_le z).trans (by
      have he := exp_le_loss (g z.1)
      have hp := Real.one_le_exp_iff.mpr (show 0 ≤ 1+|g z.1| by positivity)
      linarith))
    (fun x u hx hu => by rw [flag,Set.indicator_of_notMem (p.no_request hn hx hu)])
  simpa only [zero_add] using H.2

theorem trigger_tilted (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g) :
    Integrable (fun z => p.flag z * Real.exp (g z.1)) (law d μ) ∧
    (∫ z, p.flag z * Real.exp (g z.1) ∂law d μ) ≤ lossRate * Real.exp (-n/64) := by
  have H := loss (D := fun z => p.flag z * Real.exp (g z.1)) (b := 0) hg hn h
    (p.flag_meas.mul (hg.meas.comp measurable_fst).exp)
    (fun z => mul_nonneg (p.flag_nonneg z) (Real.exp_pos _).le) le_rfl
    (fun z => (mul_le_of_le_one_left (Real.exp_pos _).le (p.flag_le z)).trans (exp_one_le_loss _))
    (fun x u hx hu => by rw [flag,Set.indicator_of_notMem (p.no_request hn hx hu), zero_mul])
  simpa only [zero_add] using H

end Sensor
end Step
end GaussianTilts
