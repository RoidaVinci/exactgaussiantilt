module
public import GaussianTilts.BalancedFee

@[expose] public section

/-! The same deterministic reserve covers marked costs and the cost of a fresh copy. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

def reserve (k : ℕ) : ℝ := if k = 1 then 0.44 else 260

theorem reserve_curve {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q*0.00155 < 1)
    {Y : ℝ} (hy : p*0.0024 + (p*q*0.0000105)/(1-q*0.00155) ≤ Y) :
    (∑' i, ENNReal.ofReal (p*q^i * gatePrice i)) ≤ ENNReal.ofReal Y := by
  rw [enn_split]
  have ha : (∑' i, ENNReal.ofReal (p * q^(i+1) * gatePrice (i+1))) ≤
      ENNReal.ofReal (p*q*0.0000105/(1-q*0.00155)) := by
    apply geom_enn (by positivity) (by positivity) hq' _ le_rfl
    intro i
    apply ENNReal.ofReal_mono
    rw [gatePrice,pow_succ,mul_pow]
    ring_nf
    exact le_rfl
  refine (add_le_add le_rfl ha).trans ?_
  rw [gatePrice,pow_zero,mul_one,← ENNReal.ofReal_add (by positivity)
    (div_nonneg (by positivity) (sub_nonneg.mpr hq'.le))]
  exact ENNReal.ofReal_mono hy

theorem reserve_sum (k : ℕ) {V : ℕ → ℝ≥0∞}
    (h : ∀ i, V i ≤ ENNReal.ofReal (gatePrice i)) :
    (∑' i, ENNReal.ofReal (extraCoefficient k i) * V i) ≤ ENNReal.ofReal (reserve k) := by
  apply (tsum_le_tsum (g := fun i => ENNReal.ofReal (extraCoefficient k i * gatePrice i))
    (fun i => ?_)).trans
  · by_cases hk : k = 1
    · simp only [reserve,extraCoefficient,hk,ite_true]
      apply reserve_curve <;> norm_num
    · simp only [reserve,extraCoefficient,hk,ite_false]
      apply reserve_curve <;> norm_num
  dsimp only
  rw [ENNReal.ofReal_mul (extraCoefficient_pos _ _).le]
  exact mul_le_mul_right (h i) _

theorem extra_account (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    account f (fun x => (extraFee f x:ℝ≥0∞)^k) ≤ ENNReal.ofReal (reserve k) := by
  have hf := (lip_one hl).continuous.measurable
  refine (account_mono f (fun x => extra_le_sum f x hk)).trans ?_
  rw [account_sum hf (bill_meas hf _)]
  have he (i) : account f (bill f k i) =
      ENNReal.ofReal (extraCoefficient k i) * account f (gateTest f i) :=
    account_scale _ _ ENNReal.ofReal_ne_top
  simp_rw [he]
  exact reserve_sum k fun i => gate_account rearrange contract ls hd hl
    (gateTest_tested rearrange hd hl i)

end GaussianTilts.Paper.Balanced.Wrapper
