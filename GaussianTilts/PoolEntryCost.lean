module

public import GaussianTilts.PoolEntryLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Start
open Leave (width width_pos)
open Plan (expense)

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem probe_cost (d : ℕ) (p : Plan) (μ : Measure F) (ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {k : ℕ} (hk : k ≠ 0) :
    expense (law d p μ ν) (probes d F R) k = ENNReal.ofReal (width p/17) * 17^k := by
  rw [expense,integral_law p μ ν (Plan.expense_m (probes_m d) k)]
  simp [probes,hk]

theorem probe_first (d : ℕ) (hp : p.Valid) (μ : Measure F) (ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    expense (law d p μ ν) (probes d F R) 1 = ENNReal.ofReal (width p) := by
  rw [probe_cost d p μ ν one_ne_zero,pow_one,
    ← ENNReal.ofReal_ofNat (n:=17),← ENNReal.ofReal_mul (div_nonneg
      (width_pos hp).le (by norm_num)),div_mul_cancel₀ _ (by norm_num)]

theorem probe_second (d : ℕ) (hp : p.Valid) (μ : Measure F) (ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    expense (law d p μ ν) (probes d F R) 2 = ENNReal.ofReal (17*width p) := by
  have he := probe_first d hp μ ν
  rw [probe_cost d p μ ν one_ne_zero,pow_one] at he
  rw [probe_cost d p μ ν (by norm_num : (2:ℕ) ≠ 0),pow_two,← mul_assoc,
    he,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 17),ENNReal.ofReal_ofNat,mul_comm]

omit [IsProbabilityMeasure ν] in
theorem mark_cost (hp : p.Valid) (M : Data d F R) (μ : Measure F) (ν : Measure R)
    [IsProbabilityMeasure μ] (hf : Measurable f) {k : ℕ} (hk : k ≠ 0) :
    expense (law d p μ ν) (mark hp M f) k =
      ENNReal.ofReal p.total * M.markCharge f μ ν k := by
  rw [expense,integral_law p μ ν (Plan.expense_m (mark_m hp M hf) k)]
  change ENNReal.ofReal (width p/17) *
    expense (Leave.ordinaryLaw d μ) (Leave.extra hp M f) k +
      ENNReal.ofReal p.total * expense ν M.r k = _
  rw [Leave.ordinary_cost hp M μ hf hk,Leave.mark_eq M μ ν hf k,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4.65)]
  ring

def initial (p : Plan) (b : Budget) := width p + p.total*b.A
def square (p : Plan) (b : Budget) := 2*(17*width p + p.total*b.C)

theorem initial_pos (hp : p.Valid) (b : Budget) : 0 < initial p b :=
  add_pos_of_pos_of_nonneg (width_pos hp) (mul_nonneg hp.total_pos.le b.posA)

theorem square_pos (hp : p.Valid) (b : Budget) : 0 < square p b :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (width_pos hp))
    (mul_nonneg hp.total_pos.le b.posC))

theorem first (hp : p.Valid) (hf : Measurable f) (hw : M.Within f μ ν p b) :
    expense (law d p μ ν) (cost hp M f) 1 ≤ ENNReal.ofReal (initial p b) := by
  rw [Plan.expense_one]
  simp only [cost,Nat.cast_add]
  rw [lintegral_add_left (Plan.nat_m (probes_m d)),← Plan.expense_one,
    ← Plan.expense_one,probe_first d hp,mark_cost hp M μ ν hf one_ne_zero,
    initial,ENNReal.ofReal_add (width_pos hp).le (mul_nonneg hp.total_pos.le b.posA),
    ENNReal.ofReal_mul hp.total_pos.le]
  exact add_le_add le_rfl (mul_le_mul' le_rfl hw.mark)

theorem second (hp : p.Valid) (hf : Measurable f) (hw : M.Within f μ ν p b) :
    expense (law d p μ ν) (cost hp M f) 2 ≤ ENNReal.ofReal (square p b) := by
  refine (Plan.bounded_add _ (probes_m d) (mark_m hp M hf) (fun _ => le_rfl)).trans ?_
  rw [probe_second d hp,mark_cost hp M μ ν hf (by norm_num : (2:ℕ) ≠ 0),
    square,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (mul_nonneg (by norm_num) (width_pos hp).le)
      (mul_nonneg hp.total_pos.le b.posC),ENNReal.ofReal_mul hp.total_pos.le]
  exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hw.secondMark))

end Start

end GaussianTilts.Paper.Balanced.Wrapper
