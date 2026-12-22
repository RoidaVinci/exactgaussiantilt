module

public import GaussianTilts.PoolTicketIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Ledger

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

theorem extra_pos (b : Budget) (p : Plan) (j : ℕ) : 0 ≤ b.extra p j := by
  unfold Budget.extra
  have hb : 0 ≤ if p.pair j then b.B₂ else b.B₈ := by
    split
    · exact b.posB₂
    · exact b.posB₈
  split
  · exact mul_nonneg (Nat.cast_nonneg _) b.posB₁
  · exact add_nonneg b.posB₈ (mul_nonneg (Nat.cast_nonneg _) hb)

theorem extra_le (hp : p.Valid) (b : Budget) (j : ℕ) :
    b.extra p j ≤ (p.size j:ℝ)^2 * (b.B₁+b.B₂+2*b.B₈) := by
  have hs : 1 ≤ (p.size j:ℝ) := by exact_mod_cast hp.size_pos j
  have ha : (p.size j:ℝ) ≤ (p.size j:ℝ)^2 := by nlinarith
  have h₁ := b.posB₁
  have h₂ := b.posB₂
  have h₈ := b.posB₈
  have hb : (if p.pair j then b.B₂ else b.B₈) ≤ b.B₂+b.B₈ := by
    split <;> linarith
  refine le_trans (b:=(p.size j:ℝ)*(b.B₁+b.B₂+2*b.B₈)) ?_
    (mul_le_mul_of_nonneg_right ha (by linarith))
  unfold Budget.extra
  split
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (p.size j:ℝ) by positivity)]

theorem extra_sum (hp : p.Valid) (b : Budget) :
    Summable (fun j => p.W j * b.extra p j) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hp.pos j).le (extra_pos b p j))
    (fun j => ?_) (hp.second.mul_right (b.B₁+b.B₂+2*b.B₈))
  exact (mul_le_mul_of_nonneg_left (extra_le hp b j) (hp.pos j).le).trans_eq (by ring)

def extraTotal (p : Plan) (b : Budget) := ∑' j, p.W j * b.extra p j

theorem extraTotal_nonneg (hp : p.Valid) (b : Budget) : 0 ≤ extraTotal p b :=
  tsum_nonneg fun j => mul_nonneg (hp.pos j).le (extra_pos b p j)

def extraSecond (p : Plan) (b : Budget) := ∑' j, p.W j * (2*(1+(p.size j:ℝ)^2)*b.C)

theorem second_sum (hp : p.Valid) (b : Budget) :
    Summable (fun j => p.W j * (2*(1+(p.size j:ℝ)^2)*b.C)) := by
  refine ((hp.summable.add hp.second).mul_right (2*b.C)).congr ?_
  intro j
  ring

theorem extraSecond_nonneg (hp : p.Valid) (b : Budget) : 0 ≤ extraSecond p b :=
  tsum_nonneg fun j => mul_nonneg (hp.pos j).le (mul_nonneg (by positivity) b.posC)

variable [IsProbabilityMeasure μ]

theorem first_bound (hf : Measurable f) (hp : p.Valid) (h : Implements D f M μ ν)
    (hw : M.Within f μ ν p b) :
    ENNReal.ofReal p.total * Play.weighted f M μ (Play.charge hp M μ 1) ≤
      ENNReal.ofReal (extraTotal p b) := by
  rw [Play.average_cost hp M μ hf,extraTotal,ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (hp.pos j).le (extra_pos b p j)) (extra_sum hp b)]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [ENNReal.ofReal_mul (hp.pos j).le]
  exact mul_le_mul' le_rfl (first hf h hw j)

theorem second_bound (hf : Measurable f) (hp : p.Valid) (hw : M.Within f μ ν p b) :
    ENNReal.ofReal p.total * Play.weighted f M μ (Play.charge hp M μ 2) ≤
      ENNReal.ofReal (extraSecond p b) := by
  rw [Play.average_cost hp M μ hf,extraSecond,ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (hp.pos j).le (mul_nonneg (by positivity) b.posC))
      (second_sum hp b)]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [ENNReal.ofReal_mul (hp.pos j).le,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact mul_le_mul' le_rfl (second hf hw j)

end Ledger

end GaussianTilts.Paper.Balanced.Wrapper
