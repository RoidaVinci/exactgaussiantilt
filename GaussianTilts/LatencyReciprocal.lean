module

public import GaussianTilts.LatencyBlockStage
public import GaussianTilts.LatencyChoice
public import GaussianTilts.LatencyDilute

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

/-! A finite-horizon reciprocal coin. The argument i means that labels
0 through i−1 are available. Recursive calls have strictly smaller i. -/

variable {Q X : Type} [MeasurableSpace Q] [MeasurableSpace X]
    {P : ℕ → Job Q X} {f : Q → ℝ} {x : X} {a : ℕ → Toss X}
    {b u : ℝ} {p : ℕ → ℝ}

def estimate [Nonempty Q] (P : ℕ → Job Q X) (i : ℕ) : Job Q X :=
  dilute (mix (discrete ticket) (fun j =>
    if _h : j < i then level P j (estimate P j) else stop Q X))
termination_by i

def estimator (a : ℕ → Toss X) (i : ℕ) : Toss X :=
  (Toss.mix (discrete ticket) (fun j =>
    if _h : j < i then subset a j (estimator a j) else Toss.empty X)).dilute
termination_by i

namespace Profile
variable (h : Profile a x u b p)
include h

theorem sample [Nonempty Q] (ha : ∀ j, Runs (P j) f x (a j)) (i : ℕ) :
    Runs (estimate P i) f x (estimator a i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [estimate,estimator]
    apply dilute_runs
    apply mix_runs
    intro j
    by_cases hj : j < i
    · rw [dite_eq_left hj,dite_eq_left hj]
      exact h.runs j (ha j) (ih j hj)
    rw [dite_eq_right hj,dite_eq_right hj]
    exact stop_runs _ _

theorem total_M (i : ℕ) : (estimator a i).M x u 0 ≤ xp (allowance b i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [estimator,Toss.dilute_M]
    apply Toss.mix_M
    intro j
    by_cases hj : j < i
    · rw [dite_eq_left hj]
      exact (h.payment j _ (ih j hj)).trans (xp_mono (allow_mono h.large hj))
    rw [dite_eq_right hj,Toss.M_empty]
    exact xp_one (by have h0 : 0 ≤ b := by linarith [h.large]
                     unfold allowance
                     positivity)

theorem mix_mean (i : ℕ) (g : ℕ → Toss X)
    (hi : ∀ j < i, ticket j * (g j).win x = increment p j)
    (ho : ∀ j, i ≤ j → (g j).win x = 0) :
    (Toss.mix (discrete ticket) g).win x = F p i - 1 := by
  apply (ENNReal.ofReal_eq_ofReal_iff (Toss.win_nonneg _ _)
    (sub_nonneg.mpr (h.toRare.F_ge i))).mp
  rw [Toss.mix_win,← Rare.telescoping, ENNReal.ofReal_sum_of_nonneg
    (fun j _ => h.toRare.increment_nonneg j)]
  rw [tsum_eq_sum (s:=Finset.range i)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [← ENNReal.ofReal_mul (ticket_pos _).le,hi _ (Finset.mem_range.mp hj)]
  · intro j hj
    rw [ho j (by simpa using hj),ENNReal.ofReal_zero,mul_zero]

theorem total_win (i : ℕ) : (estimator a i).win x = F p i/2 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [estimator,Toss.dilute_win]
    rw [h.mix_mean i]
    · ring
    · intro j hj
      rw [dite_eq_left hj]
      exact h.mean j _ (ih j hj)
    · intro j hj
      rw [dite_eq_right (not_lt.mpr hj),Toss.win_empty]

end Profile

def payment [Nonempty Q] (P : ℕ → Job Q X) (j : ℕ) : Job Q X :=
  both (estimate P j) (estimate P (j+1))

def bonus (a : ℕ → Toss X) (j : ℕ) : Toss X :=
  (estimator a j).both (estimator a (j+1))

namespace Profile
variable (h : Profile a x u b p)
include h

theorem bonus_runs [Nonempty Q] (ha : ∀ j, Runs (P j) f x (a j)) (j : ℕ) :
    Runs (Bounded.payment P j) f x (bonus a j) :=
  both_runs (h.sample ha j) (h.sample ha (j+1))

theorem bonus_win (j : ℕ) : p j * (bonus a j).win x = increment p j / 4 := by
  rw [bonus,Toss.both_win,h.total_win,h.total_win,h.toRare.increment_eq]
  ring

theorem bonus_M (j : ℕ) :
    (bonus a j).M x u 0 ≤ xp (allowance b j + allowance b (j+1)) := by
  unfold bonus
  refine (Toss.both_le _ _ x u 0 (h.total_M (j+1))).trans ?_
  have h0 : 0 ≤ allowance b (j+1) := by linarith [allow_large h.large j]
  refine ((estimator a j).M_bonus x u h0).trans ?_
  rw [← xp_mul]
  exact mul_le_mul' (h.total_M j) le_rfl

theorem paid_M (j : ℕ) :
    ENNReal.ofReal (p j) * (xp (priceCap b j) * (bonus a j).M x u 0)
      ≤ ENNReal.ofReal (chance j) := by
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (h.bound j))
    (mul_le_mul' le_rfl (h.bonus_M j))).trans ?_
  change xp (-exponent b j) * (xp _ * xp _) ≤ _
  rw [xp_mul (priceCap _ _),xp_mul]
  exact xp_chance j (final_bound h.large j)

end Profile

end GaussianTilts.Latency.Bounded
