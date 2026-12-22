module

public import GaussianTilts.PoolTrialLaw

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

open Plan (expense expense_one)

theorem ticket_cost (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] {k : ℕ} (hk : k ≠ 0) (s : Signal d) :
    (∫⁻ t, (bill p M (t,s):ℝ≥0∞)^k ∂hp.ticketLaw μ) =
      Leave.read (fun _ => 0) (Play.charge hp M μ k) s := by
  rcases s with x|x|x
  · simp [bill,combine,hk,Leave.read]
  · simp [bill,combine,hk,Leave.read]
  · rfl

omit [IsProbabilityMeasure ν] in
theorem extra_cost (hp : p.Valid) (h : Implements D f M μ ν) (hf : Measurable f)
    {k : ℕ} (hk : k ≠ 0) :
    expense (raw d hp μ ν) (extra hp M f) k =
      ENNReal.ofReal p.total * Play.weighted f M μ (Play.charge hp M μ k) := by
  have hz : Leave.immediate f (fun _ => 0) = 0 := by simp [Leave.immediate]
  rw [expense,raw,lintegral_prod _ (Plan.expense_m (extra_m hp M hf) k).aemeasurable,
    ← zero_add (ENNReal.ofReal p.total * _),← hz,
    ← Start.entry_law hp h hf measurable_const (Play.charge_m hp M μ k)]
  exact lintegral_congr fun t => ticket_cost hp M μ hk (Start.output hp M f t)

theorem initial_cost (hp : p.Valid) (M : Data d F R) (μ : Measure F) (ν : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hf : Measurable f) (k : ℕ) :
    expense (raw d hp μ ν) (fun t => Start.cost hp M f t.1) k =
      expense (Start.law d p μ ν) (Start.cost hp M f) k :=
  measurePreserving_fst.lintegral_comp (Plan.expense_m (Start.cost_m hp M hf) k)

theorem first (hp : p.Valid) (h : Implements D f M μ ν) (hf : Measurable f)
    (hw : M.Within f μ ν p b) :
    expense (raw d hp μ ν) (cost hp M f) 1 ≤ ENNReal.ofReal (b.mean p) := by
  have hm : Measurable (fun t : Tape p d F R => Start.cost hp M f t.1) :=
    (Start.cost_m hp M hf).comp measurable_fst
  rw [expense_one]
  simp only [cost,Nat.cast_add]
  rw [lintegral_add_left (Plan.nat_m hm),← expense_one,← expense_one,
    initial_cost hp M μ ν hf,extra_cost hp h hf one_ne_zero,
    show b.mean p = Start.initial p b + Ledger.extraTotal p b by rfl,
    ENNReal.ofReal_add (Start.initial_pos hp b).le (Ledger.extraTotal_nonneg hp b)]
  exact add_le_add (Start.first hp hf hw) (Ledger.first_bound hf hp h hw)

def secondFee (p : Plan) (b : Budget) := 2*(Start.square p b + Ledger.extraSecond p b)

theorem secondFee_pos (hp : p.Valid) (b : Budget) : 0 < secondFee p b :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (Start.square_pos hp b)
    (Ledger.extraSecond_nonneg hp b))

theorem second (hp : p.Valid) (h : Implements D f M μ ν) (hf : Measurable f)
    (hw : M.Within f μ ν p b) :
    expense (raw d hp μ ν) (cost hp M f) 2 ≤ ENNReal.ofReal (secondFee p b) := by
  have hm : Measurable (fun t : Tape p d F R => Start.cost hp M f t.1) :=
    (Start.cost_m hp M hf).comp measurable_fst
  refine (Plan.bounded_add _ hm (extra_m hp M hf) (fun _ => le_rfl)).trans ?_
  rw [initial_cost hp M μ ν hf,extra_cost hp h hf (by norm_num : (2:ℕ) ≠ 0),
    secondFee,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (Start.square_pos hp b).le (Ledger.extraSecond_nonneg hp b)]
  exact mul_le_mul' le_rfl (add_le_add (Start.second hp hf hw) (Ledger.second_bound hf hp hw))

end Try

end GaussianTilts.Paper.Balanced.Wrapper
