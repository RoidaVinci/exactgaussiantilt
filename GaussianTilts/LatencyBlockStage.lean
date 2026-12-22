module

public import GaussianTilts.LatencyPartial
public import GaussianTilts.LatencyAnd
public import GaussianTilts.LatencyFactoryCode

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

/-! One label in the finite-horizon reciprocal correction.
The previous estimator is encoded as a coin of mean Fⱼ/2. -/

variable {Q X : Type} [MeasurableSpace Q] [MeasurableSpace X]
    {P : ℕ → Job Q X} {f : Q → ℝ} {x : X} {a : ℕ → Toss X}
    {b u : ℝ} {p : ℕ → ℝ}

structure Profile (a : ℕ → Toss X) (x : X) (u b : ℝ) (p : ℕ → ℝ) : Prop extends Rare b p where
  wins : ∀ j, (a j).win x = p j
  budget : ∀ j t, u * (a j).cost (x,t) ≤ priceCap b j

def level [Nonempty Q] (P : ℕ → Job Q X) (j : ℕ) (W : Job Q X) :=
  both (factory (both (P j) W) (factor j) (factor_ge j)) W
def subset (a : ℕ → Toss X) (j : ℕ) (W : Toss X) : Toss X :=
  (((a j).both W).factory (factor j) (factor_ge j)).both W

namespace Profile
variable (h : Profile a x u b p)
include h

theorem valid (j : ℕ) (W : Toss X) : ((a j).both W).win x ≤ 1/(100*(size (factor j):ℝ)) := by
  rw [Toss.both_win,h.wins]
  exact (mul_le_of_le_one_right (h.nonneg j) (W.win_le x)).trans (h.toRare.small j)

theorem runs [Nonempty Q] (j : ℕ) {W : Toss X} {D : Job Q X}
    (ha : Runs (P j) f x (a j)) (hW : Runs D f x W) :
    Runs (level P j D) f x (subset a j W) :=
  both_runs (factory_runs (both_runs ha hW) _ _ (h.valid j W)) hW

theorem mean (j : ℕ) (W : Toss X) (hW : W.win x = F p j/2) :
    ticket j * (subset a j W).win x = increment p j := by
  rw [subset,Toss.both_win,Toss.factory_win _ _ _ _ (h.valid j W),Toss.both_win,h.wins,hW]
  exact h.toRare.amplified j

theorem input_M (j : ℕ) (W : Toss X) (hW : W.M x u 0 ≤ xp (allowance b j)) :
    ((a j).both W).M x u (exponent b j/2) ≤ xp (unitCap b j) := by
  let v := exponent b j
  have hx : allowance b j ≤ v/8 :=
    (allow_mono h.large (Nat.le_succ j)).trans (allow_le h.large j)
  have h1 : W.M x u (v/2) ≤ xp (v/8+v/2) := by
    rw [← xp_mul]
    exact (W.M_bonus x u (by unfold v; linarith [exp_large h.large j] :
      0 ≤ v/2)).trans (mul_le_mul' (hW.trans (xp_mono hx)) le_rfl)
  have h2 : ENNReal.ofReal ((a j).win x) ≤ xp (-v) := by
    rw [h.wins]
    exact ENNReal.ofReal_le_ofReal (h.bound j)
  refine ((a j).both_fixed W x u (v/2) (h.budget j)).trans ?_
  unfold unitCap
  rw [← xp_mul]
  refine mul_le_mul' le_rfl ((add_le_add le_rfl (mul_le_mul' h2 h1)).trans ?_)
  rw [xp_mul,← ENNReal.ofReal_one, xp,← ENNReal.ofReal_add zero_le_one (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (unit_bound h.large j)

theorem payment (j : ℕ) (W : Toss X) (hW : W.M x u 0 ≤ xp (allowance b j)) :
    (subset a j W).M x u 0 ≤ xp (allowance b (j+1)) := by
  have hw := (allow_mono h.large (Nat.le_succ j)).trans (allow_le h.large j)
  unfold subset
  refine (Toss.both_le _ _ x u 0 (hW.trans (xp_mono hw))).trans ?_
  exact Toss.factory_M (factor_ge j) (h.valid j W) (exp_large h.large j)
    (allow_large h.large j) (allow_le h.large j) (h.input_M j W hW) (per_block h.large j)
end Profile

end GaussianTilts.Latency.Bounded
