module

public import GaussianTilts.PoolLevelLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Plan
variable {p : Plan} {j : ℕ} {T s : ℝ} {F : Type} [MeasurableSpace F]
    {μ : Measure F} [IsProbabilityMeasure μ] {Y : F → ℝ} {c : F → ℕ}

def expense (μ : Measure F) (c : F → ℕ) (k : ℕ) :=
  ∫⁻ t, (c t : ℝ≥0∞)^k ∂μ

theorem expense_one (μ : Measure F) (c : F → ℕ) :
    expense μ c 1 = ∫⁻ t, (c t : ℝ≥0∞) ∂μ := by simp [expense]

theorem expense_m (hc : Measurable c) (k : ℕ) :
    Measurable (fun t => (c t : ℝ≥0∞)^k) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^k)).comp hc

theorem nat_m (hc : Measurable c) : Measurable (fun t => (c t : ℝ≥0∞)) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp hc

theorem allCost_meas (p : Plan) (j : ℕ) (hc : Measurable c) :
    Measurable (p.allCost j c) :=
  allCost_m (hc.comp measurable_snd) measurable_id

theorem cost_sum (μ : Measure F) [IsProbabilityMeasure μ] (p : Plan) (j : ℕ)
    (hc : Measurable c) (k : ℕ) :
    (∫⁻ t, ∑ i, (c (t i) : ℝ≥0∞)^k ∂p.law j μ) =
      (p.size j:ℝ≥0∞) * expense μ c k := by
  rw [lintegral_finsetSum _ (fun i _ => show Measurable (fun t : p.Slot j → F => (c (t i):ℝ≥0∞)^k) from (expense_m hc k).comp (measurable_pi_apply i))]
  have he (i : p.Slot j) :
      (∫⁻ t, (c (t i):ℝ≥0∞)^k ∂p.law j μ) = expense μ c k :=
    (measurePreserving_eval (fun _ : p.Slot j => μ) i).lintegral_comp (expense_m hc k)
  simp [he,Slot]

theorem allCost_first (μ : Measure F) [IsProbabilityMeasure μ] (p : Plan) (j : ℕ)
    (hc : Measurable c) :
    (∫⁻ t, (p.allCost j c t:ℝ≥0∞) ∂p.law j μ) =
      (p.size j:ℝ≥0∞) * expense μ c 1 := by
  simpa only [allCost,Nat.cast_sum,pow_one] using cost_sum μ p j hc 1

theorem allCost_second (μ : Measure F) [IsProbabilityMeasure μ] (p : Plan) (j : ℕ)
    (hc : Measurable c) :
    (∫⁻ t, (p.allCost j c t:ℝ≥0∞)^2 ∂p.law j μ) ≤
      (p.size j:ℝ≥0∞)^2 * expense μ c 2 := by
  rw [pow_two,mul_assoc,← cost_sum μ p j hc 2,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun t => ?_
  have h : (∑ i, c (t i))^2 ≤ p.size j * ∑ i, c (t i)^2 := by
    simpa [Slot] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : p.Slot j => (1:ℕ)) (fun i => c (t i))
  exact_mod_cast h

theorem pair_sq (a b : ℕ) :
    ((a:ℝ≥0∞)+b)^2 ≤ 2*((a:ℝ≥0∞)^2+(b:ℝ≥0∞)^2) := by
  have h : (a+b)^2 ≤ 2*(a^2+b^2) := by
    have h' : ((a:ℝ)+b)^2 ≤ 2*((a:ℝ)^2+(b:ℝ)^2) := by nlinarith [sq_nonneg ((a:ℝ)-b)]
    exact_mod_cast h'
  exact_mod_cast h

theorem bounded_add (μ : Measure F) {a b : F → ℕ} (ha : Measurable a)
    (_hb : Measurable b) {g : F → ℕ} (hle : ∀ t, g t ≤ a t + b t) :
    expense μ g 2 ≤ 2*(expense μ a 2+expense μ b 2) := by
  rw [expense,expense,expense,← lintegral_add_left (expense_m ha 2),
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  exact lintegral_mono fun t =>
    (pow_le_pow_left₀ bot_le (show (g t:ℝ≥0∞) ≤ a t + (b t:ℝ≥0∞) by exact_mod_cast hle t) _).trans
      (pair_sq (a t) (b t))

theorem cost_second (p : Plan) (j : ℕ) (T s : ℝ) (Y : F → ℝ) (μ : Measure F)
    [IsProbabilityMeasure μ] (hc : Measurable c) :
    expense (p.levelLaw j μ) (p.work j T s Y c) 2 ≤
      2 * ((1+(p.size j:ℝ≥0∞)^2)*expense μ c 2) := by
  let a := fun u : p.Board j F => c u.1.1
  let b := fun u : p.Board j F => p.allCost j c u.1.2
  have ha : Measurable a := hc.comp measurable_fst.fst
  have hb : Measurable b := (allCost_meas p j hc).comp measurable_fst.snd
  have h : ∀ u, p.work j T s Y c u ≤ a u+b u := by
    intro u
    refine Nat.add_le_add ?_ ?_
    · unfold one a
      split <;> simp
    · by_cases hu : u ∈ p.used j T s Y
      · rw [indicator_of_mem hu]
      · rw [indicator_of_notMem hu]
        exact bot_le
  have he : expense (p.levelLaw j μ) a 2 = expense μ c 2 :=
    (measurePreserving_fst.comp measurePreserving_fst).lintegral_comp (expense_m hc 2)
  have hk : expense (p.levelLaw j μ) b 2 = expense (p.law j μ) (p.allCost j c) 2 :=
    (measurePreserving_snd.comp measurePreserving_fst).lintegral_comp
      (expense_m (allCost_meas p j hc) 2)
  rw [add_mul,one_mul]
  exact (bounded_add _ ha hb h).trans
    (mul_le_mul' le_rfl (add_le_add he.le (hk.trans_le (allCost_second μ p j hc))))

end Plan

end GaussianTilts.Paper.Balanced.Wrapper
