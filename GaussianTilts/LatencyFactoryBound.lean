module

public import GaussianTilts.LatencyFactoryProduct
public import GaussianTilts.LatencyLottery

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

theorem xp_chance {u : ℝ} (n : ℕ) (h : u ≤ -((n:ℝ)+1)) :
    xp u ≤ ENNReal.ofReal (chance n) := by
  refine (xp_mono h).trans (ENNReal.ofReal_le_ofReal ?_)
  have a : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith [add_one_le_exp 1]
  rw [show -((n:ℝ)+1) = (↑(n+1:ℕ):ℝ)*(-1) by push_cast; ring, exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le a _

theorem chance_total : (∑' j, ENNReal.ofReal (chance j)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (chance_pos j).le) chance_sum.summable,
    chance_sum.tsum_eq,ENNReal.ofReal_one]

theorem xp_add_one {x y : ℝ} (hy : 1 ≤ y) (hx : x + 1 ≤ y) : xp x + 1 ≤ xp y := by
  calc
    _ ≤ xp (y-1)+xp (y-1) := add_le_add (xp_mono (by linarith)) (xp_one (by linarith))
    _ ≤ xp 1 * xp (y-1) := by rw [← two_mul]; exact mul_le_mul' xp_two le_rfl
    _ = _ := by rw [xp_mul]; congr 1; ring

namespace Toss
variable {X : Type} [MeasurableSpace X] {a : Toss X} {x : X} {A u v w d : ℝ}

/-- Exponential growth is controlled jointly with the success bonus.
No conditional independence between the bit and the cost is needed. -/
theorem factory_M (hA : 1 ≤ A) (hp : a.win x ≤ 1/(100*(size A:ℝ)))
    (hv : 8 ≤ v) (hw : 1 ≤ w) (hw' : w ≤ v/8)
    (hd : a.M x u (v/2) ≤ xp d) (hd' : size A*d + 1 ≤ w) :
    (a.factory A hA).M x u (v/8) ≤ xp w := by
  let n := size A
  let t := v/2
  let y := v/8
  let Z := fun k => a.reserve x u t y n k
  let F := fun s => a.bill x u t n s + ∑' k, Z k s
  have hm (k : ℕ) : Measurable (Z k) := a.reserve_m x u t y n k
  have hf : Measurable F := (a.bill_m x u t n).add (Measurable.tsum hm)
  have h₁ : (a.factory A hA).M x u y ≤ ∫⁻ s, F s ∂stream := by
    rw [factory,encode_M,← (measurePreserving_fst
      (ν:=volume (α:=unitInterval))).lintegral_comp hf]
    refine lintegral_mono_ae ?_
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (a.halt_ae x hA hp)]
      with p h
    exact a.factory_path x u t (by unfold y; linarith) (scale A hA) p.2 h
  have h₂ (k : ℕ) : (∫⁻ s, Z k s ∂stream) ≤ ENNReal.ofReal (chance k) := by
    refine (a.reserve_integral x u t y n k hd).trans (xp_chance _ ?_)
    have hu : (n:ℝ)*d+1 ≤ w := hd'
    unfold t y
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  refine h₁.trans ?_
  unfold F
  rw [lintegral_add_left (a.bill_m _ _ _ _),lintegral_tsum (fun k => (hm k).aemeasurable),
    bill_integral]
  refine (add_le_add (pow_le_pow_left₀ zero_le hd n)
    ((tsum_le_tsum h₂).trans_eq chance_total)).trans ?_
  rw [xp_pow]
  exact xp_add_one hw hd'

end Toss

end GaussianTilts.Latency.Bounded
