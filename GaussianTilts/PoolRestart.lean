module

public import GaussianTilts.PoolTrialCost
public import GaussianTilts.AllocWork

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Try

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Plan (expense)
open Allocation (queryCost queryCost_pow queryMoment)
open Allocation.Restart (stream report)

omit [IsProbabilityMeasure ν] in
theorem success_ne (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f) :
    law d hp μ ν (event hp M f) ≠ 0 := by
  have he := success_bound hp h hf
  intro he'
  simp [he'] at he

theorem report_target (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f) :
    (stream (law d hp μ ν)).map (report (event hp M f) (out hp M f)) = target f := by
  have he := success_ne hp h hf
  rw [Allocation.Restart.report_law _ (event_m hp M hf.measurable) he
      (out_m hp M hf.measurable),conditional hp h hf,
      smul_smul, ENNReal.inv_mul_cancel he (measure_ne_top _ _),one_smul]

theorem geom (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f)
    {r : ℝ} (hr : 1 ≤ r) :
    queryCost (stream (law d hp μ ν)) (Allocation.Restart.count (event hp M f) (cost hp M f)) r ≤
      ENNReal.ofReal (r*Start.mass p) * queryCost (law d hp μ ν) (cost hp M f) r := by
  let q := law d hp μ ν (event hp M f)
  have hq : 0 < q.toReal := ENNReal.toReal_pos (success_ne hp h hf) (measure_ne_top _ _)
  have ht : 1 ≤ Start.mass p * q.toReal := by
    have ha := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) (success_bound hp h hf)
    rw [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Start.mass_pos hp).le] at ha
    exact ha
  refine (Allocation.Restart.cost_bound (event_m hp M hf.measurable)
    (cost_m hp M hf.measurable) hq (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm hr).trans ?_
  exact mul_le_mul' (ENNReal.ofReal_mono ((div_le_iff₀ hq).mpr
    (by rw [mul_assoc]; simpa using mul_le_mul_of_nonneg_left ht (show 0 ≤ r by linarith)))) le_rfl

theorem expense_eq {X : Type} [MeasurableSpace X] (τ : Measure X) (c : X → ℕ)
    {k : ℕ} (hk : 0 < k) : expense τ c k = (queryCost τ c k)^k := by
  rw [← ENNReal.rpow_natCast,queryCost_pow τ c (by positivity),queryMoment]
  simp only [ENNReal.rpow_natCast,expense]

theorem spent (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f)
    {k : ℕ} (hk : 0 < k) :
    expense (stream (law d hp μ ν)) (Allocation.Restart.count (event hp M f) (cost hp M f)) k ≤
      ENNReal.ofReal ((k:ℝ)*Start.mass p)^k *
        ((ENNReal.ofReal (Start.mass p))⁻¹ * expense (raw d hp μ ν) (cost hp M f) k) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [expense_eq _ _ hk]
  refine (pow_le_pow_left₀ bot_le (geom hp h hf hk') k).trans_eq ?_
  rw [mul_pow,← expense_eq _ _ hk,law,expense,lintegral_smul_measure,smul_eq_mul]
  rfl

theorem mean_bound (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f)
    (hw : M.Within f μ ν p b) :
    expense (stream (law d hp μ ν)) (Allocation.Restart.count (event hp M f) (cost hp M f)) 1 ≤
      ENNReal.ofReal (b.mean p) := by
  refine (spent hp h hf (by decide : 0 < 1)).trans ?_
  rw [Nat.cast_one,one_mul,pow_one,ENNReal.mul_inv_cancel_left
    (ENNReal.ofReal_pos.mpr (Start.mass_pos hp)).ne' ENNReal.ofReal_ne_top]
  exact first hp h hf.measurable hw

def restartFee (p : Plan) (b : Budget) := 4*Start.mass p*secondFee p b

theorem restartFee_pos (hp : p.Valid) (b : Budget) : 0 < restartFee p b :=
  mul_pos (mul_pos (by norm_num) (Start.mass_pos hp)) (secondFee_pos hp b)

theorem square_bound (hp : p.Valid) (h : Implements D f M μ ν) (hf : IsInput 1 f)
    (hw : M.Within f μ ν p b) :
    expense (stream (law d hp μ ν)) (Allocation.Restart.count (event hp M f) (cost hp M f)) 2 ≤
      ENNReal.ofReal (restartFee p b) := by
  refine (spent hp h hf (by decide : 0 < 2)).trans ?_
  have hm := Start.mass_pos hp
  rw [Nat.cast_ofNat,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),mul_pow,
    pow_two (ENNReal.ofReal (Start.mass p)),mul_assoc, mul_assoc,ENNReal.mul_inv_cancel_left
      (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top,← mul_assoc,
    ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),← ENNReal.ofReal_mul
      (by norm_num : (0:ℝ) ≤ 2^2),show (2:ℝ)^2 = 4 by norm_num,restartFee,
    ENNReal.ofReal_mul (mul_pos (by norm_num : (0:ℝ) < 4) hm).le]
  exact mul_le_mul' le_rfl (second hp h hf.measurable hw)

end Try

end GaussianTilts.Paper.Balanced.Wrapper
