module

public import GaussianTilts.StepMixture

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Step

/-! Pay for the complete central and local reverse trials, including
unsuccessful draws. The mixture probability is taken to the power 1/r,
so the estimate uses only the r-th moment on either branch. -/

open Allocation
variable {d m : ℕ} {n r A B C : ℝ}
  {Ω U V : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure Ω} {η : Measure U} {ν : Measure V}
  {c : BackTape d Ω m U V → ℕ}

def mixCost (A : ℝ) := (1 + Local.reverseCap) * A

theorem mixCost_ge (hA : 1 ≤ A) : 1 ≤ mixCost A :=
  one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (zero_le_one.trans Local.reverseCap_ge)) hA

theorem weight_root (hr : 1 ≤ r) (hn : 24 ≤ n) (d : ℕ) :
    weight d n ^ (1/r) ≤ Local.reverseCap * Real.exp (-√n/(256*r)) := by
  have hr' : 0 < r := by linarith
  have hm : Local.mass d ^ (1/r) ≤ Local.reverseCap := by
    refine (Real.rpow_le_rpow_of_exponent_le (Local.mass_ge d)
      (div_le_self zero_le_one hr)).trans ?_
    rw [Real.rpow_one]
    exact Local.mass_le d
  have he : kappa n ^ (1/r) ≤ Real.exp (-√n/(256*r)) := by
    rw [kappa,← Real.exp_mul,Real.exp_le_exp]
    have hs : 0 < √n := Real.sqrt_pos.mpr (by linarith)
    field_simp
    linarith
  rw [weight,Real.mul_rpow (kappa_pos _).le (Local.mass_pos _).le,mul_comm]
  exact mul_le_mul hm he (Real.rpow_nonneg (kappa_pos _).le _) (zero_le_one.trans Local.reverseCap_ge)

theorem back_split_cost (hc : Measurable c) (hr : 1 ≤ r) (n : ℝ) :
    queryCost (backLaw d μ m η ν n) c r ≤
      queryCost (centralLaw d μ m η) (fun t => c (.inl t)) r +
      ENNReal.ofReal (weight d n) ^ (1/r) *
        queryCost (localLaw d μ m ν) (fun t => c (.inr t)) r := by
  have hr' : 0 < r := by linarith
  have hp : 0 ≤ 1/r := by positivity
  have hm : Measurable (fun t => (c t : ℝ≥0∞)^r) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞)^r)).comp hc
  have hi : (ENNReal.ofReal (mass d n))⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_mono (mass_ge d n)))
  rw [queryCost_moment _ _ hr',queryMoment,back_integral n hm]
  refine (ENNReal.rpow_le_rpow (mul_le_of_le_one_left' hi) hp).trans ?_
  refine (ENNReal.rpow_add_le_add_rpow _ _ hp (div_le_self zero_le_one hr)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp,queryCost_moment _ _ hr',queryCost_moment _ _ hr']
  rfl

theorem back_cost (hc : Measurable c) (hr : 1 ≤ r) (hn : 24 ≤ n)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcen : queryCost (centralLaw d μ m η) (fun t => c (.inl t)) r ≤
      ENNReal.ofReal (C + A*Real.exp (-√n/(256*r))*(1+B)))
    (hloc : queryCost (localLaw d μ m ν) (fun t => c (.inr t)) r ≤
      ENNReal.ofReal (C + A*(1+B))) :
    queryCost (backLaw d μ m η ν n) c r ≤ ENNReal.ofReal
      (mixCost A*C + mixCost A*Real.exp (-√n/(256*r))*(1+B)) := by
  have hp := zero_le_one.trans hA
  have hR := zero_le_one.trans Local.reverseCap_ge
  have hr' : 0 < r := by linarith
  have hw : ENNReal.ofReal (weight d n) ^ (1/r) ≤
      ENNReal.ofReal (Local.reverseCap * Real.exp (-√n/(256*r))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (weight_pos _ _).le (by positivity)]
    exact ENNReal.ofReal_mono (weight_root hr hn d)
  refine (back_split_cost hc hr n).trans ((add_le_add hcen (mul_le_mul' hw hloc)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_mono
  have he : Real.exp (-√n/(256*r)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (by positivity))
  have hk : 1 + Local.reverseCap * Real.exp (-√n/(256*r)) ≤ mixCost A :=
    (add_le_add (le_refl 1) (mul_le_of_le_one_right hR he)).trans
      (le_mul_of_one_le_right (by positivity) hA)
  have hh := mul_le_mul_of_nonneg_right hk hC
  unfold mixCost at *
  linarith

end GaussianTilts.Step
