module

public import GaussianTilts.LatencyFactoryBase
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

open Paper.BlockCoin (ones)

theorem xp_pow (z : ℝ) (k : ℕ) : xp z ^ k = xp (k*z) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,xp_mul,Nat.cast_add_one,add_mul,one_mul]

theorem price_exp (u v : ℝ) (n : ℕ) (b : Bool) :
    price u v n b = xp (u*n + v*b.toNat) := by
  cases b <;> simp [price,xp_mul]

namespace Toss
variable {X : Type} [MeasurableSpace X]

def bill (a : Toss X) (x : X) (u v : ℝ) (k : ℕ) (t : Blocks) :=
  ∏ i ∈ Finset.range k, price u v (a.cost (x,t i)) (a.bit (x,t i))

theorem bill_eq (a : Toss X) (x : X) (u v : ℝ) (k : ℕ) (t : Blocks) :
    a.bill x u v k t = xp (u*a.length x t k + v*ones (a.bits x t) k) := by
  induction k with
  | zero => simp [bill,length,ones]
  | succ k ih =>
    unfold bill at *
    rw [Finset.prod_range_succ, ih, price_exp, xp_mul]
    congr 1
    simp only [length,ones,bits,Finset.sum_range_succ,Nat.cast_add]
    ring

theorem bill_m (a : Toss X) (x : X) (u v : ℝ) (k : ℕ) :
    Measurable (a.bill x u v k) :=
  Finset.measurable_prod _ (f:=fun (i : ℕ) (t : Blocks) =>
    price u v (a.cost (x,t i)) (a.bit (x,t i))) fun i _ =>
      (a.paid_m x u v).comp (measurable_pi_apply i)

theorem bill_integral (a : Toss X) (x : X) (u v : ℝ) (k : ℕ) :
    (∫⁻ t, a.bill x u v k t ∂stream) = a.M x u v ^ k := by
  let F : ℝ → ℝ≥0∞ := fun s => price u v (a.cost (x,s)) (a.bit (x,s))
  have ha : Measurable F := a.paid_m x u v
  have hi : iIndepFun (fun i (t : Blocks) => F (t i)) stream :=
    iIndepFun_infinitePi (X:=fun _ => F) fun _ => ha
  have h (i : ℕ) : (∫⁻ t, F (t i) ∂stream) = a.M x u v :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw) i).lintegral_comp ha
  have e := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range k)
    (fun i (t : Blocks) => F (t i)) hi (fun i => ha.comp (measurable_pi_apply _))
  simp_rw [h,Finset.prod_const,Finset.card_range] at e
  exact e

def reserve (a : Toss X) (x : X) (u v w : ℝ) (n b : ℕ) (t : Blocks) :=
  xp (w - v*(b+1:ℝ)) * a.bill x u v (n*(b+1)) t

theorem reserve_m (a : Toss X) (x : X) (u v w : ℝ) (n b : ℕ) :
    Measurable (a.reserve x u v w n b) :=
  measurable_const.mul (a.bill_m x u v _)

theorem reserve_integral (a : Toss X) (x : X) (u v w : ℝ) (n b : ℕ)
    {d : ℝ} (hd : a.M x u v ≤ xp d) :
    (∫⁻ t, a.reserve x u v w n b t ∂stream) ≤ xp (w+(n*d-v)*(b+1:ℝ)) := by
  unfold reserve
  rw [lintegral_const_mul' _ _ (xp_ne_top _),bill_integral]
  refine (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hd _)).trans_eq ?_
  rw [xp_pow,xp_mul]
  push_cast
  congr 1
  ring

/-- On a positive stopping path the sum of all input ones is exactly
the number of blocks. Exponential weighting of those ones pays for the
extra call which a positive output can trigger. -/
theorem factory_path (a : Toss X) (x : X) (u v : ℝ) {w : ℝ} (hw : 0 ≤ w)
    {n : ℕ} (r : ℕ → unitInterval) {t : Blocks} (b : unitInterval)
    (ht : a.bits x t ∈ halted n) :
    price u w (a.factoryCost n (x,t,b)) (a.factoryBit n r (x,t,b)) ≤
      a.bill x u v n t + ∑' k, a.reserve x u v w n k t := by
  let j := endBlock n (a.bits x t)
  have hs : a.bits x t ∈ Paper.BlockCoin.stop n j := endBlock_spec ht
  by_cases hh : 0 < ones (a.bits x t) (n*(j+1))
  · have hj := Coin.positive_stop hs hh
    refine le_trans ?_ (le_add_left (le_refl _) : (∑' k, a.reserve x u v w n k t) ≤
      a.bill x u v n t + ∑' k, a.reserve x u v w n k t)
    refine le_trans ?_ (le_tsum (fun k => a.reserve x u v w n k t) j)
    rw [reserve,bill_eq,hj,Nat.cast_add_one,xp_mul]
    have hc : a.factoryCost n (x,t,b) = a.length x t (n*(j+1)) := rfl
    rw [hc,price,show w - v*(j+1:ℝ) + (u*a.length x t (n*(j+1))+v*(j+1:ℝ)) =
        u*a.length x t (n*(j+1))+w by ring,← xp_mul]
    refine mul_le_mul' le_rfl ?_
    cases a.factoryBit n r (x,t,b)
    · exact xp_one hw
    · exact le_rfl
  · have he : j = 0 := by
      by_contra hj
      have h := hs.2 0 (Nat.pos_of_ne_zero hj)
      have hh' : n*(0+1) ≤ n*(j+1) := Nat.mul_le_mul_left _ (by omega)
      exact hh (lt_of_lt_of_le (by omega : 0 < ones (a.bits x t) (n*(0+1)))
        (Coin.ones_mono (a.bits x t) hh'))
    have h0 : ones (a.bits x t) n = 0 := by simpa [he] using Nat.eq_zero_of_not_pos hh
    have hy : a.factoryBit n r (x,t,b) = false := by
      simp only [factoryBit,bundle,returns_iff hs,hh,false_and,ite_false]
    have hc : a.factoryCost n (x,t,b) = a.length x t n := by
      change a.length x t (n*(j+1)) = _
      simp [he]
    rw [hy,hc,price,premium_false,mul_one,bill_eq,h0]
    simp

end Toss

end GaussianTilts.Latency.Bounded
