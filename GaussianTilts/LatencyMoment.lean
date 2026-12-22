module

public import GaussianTilts.LatencyFlags
public import GaussianTilts.ProgramRepeat

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

/-! A binary random routine with a measurable pathwise upper cost,
represented on a standard normal seed. The exponential moment includes
an optional bonus on success. This allows the count and the answer to
be dependent. -/

def xp (x : ℝ) := ENNReal.ofReal (exp x)
@[simp] theorem xp_zero : xp 0 = 1 := by simp [xp]
theorem xp_ne_top (x : ℝ) : xp x ≠ ⊤ := ENNReal.ofReal_ne_top
theorem xp_pos (x : ℝ) : 0 < xp x := ENNReal.ofReal_pos.mpr (exp_pos _)
theorem xp_mono {x y : ℝ} (h : x ≤ y) : xp x ≤ xp y := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)
theorem xp_mul (x y : ℝ) : xp x * xp y = xp (x+y) := by
  rw [xp,xp,xp,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
theorem xp_one {x : ℝ} (h : 0 ≤ x) : 1 ≤ xp x := xp_zero.symm.trans_le (xp_mono h)
theorem xp_two : 2 ≤ xp 1 := by
  have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  simpa [xp] using ENNReal.ofReal_le_ofReal h

def premium (v : ℝ) (b : Bool) := if b then xp v else 1
def price (u v : ℝ) (n : ℕ) (b : Bool) := xp (u*n) * premium v b

@[simp] theorem premium_true (v : ℝ) : premium v true = xp v := rfl
@[simp] theorem premium_false (v : ℝ) : premium v false = 1 := rfl
@[simp] theorem premium_zero (b : Bool) : premium 0 b = 1 := by cases b <;> simp
@[simp] theorem price_zero (u : ℝ) (n : ℕ) (b : Bool) : price u 0 n b = xp (u*n) := by
  simp [price]
theorem price_ne_top (u v : ℝ) (n : ℕ) (b : Bool) : price u v n b ≠ ⊤ := by
  cases b <;> simp [price,xp_mul,xp_ne_top]

structure Toss (X : Type) [MeasurableSpace X] where
  bit : X × ℝ → Bool
  cost : X × ℝ → ℕ
  mb : Measurable bit
  mc : Measurable cost

abbrev Job (Q X : Type) [MeasurableSpace Q] [MeasurableSpace X] := Program Q (X × ℝ) Bool

variable {Q X : Type} [MeasurableSpace Q] [MeasurableSpace X] {P : Job Q X} {f : Q → ℝ}
  {x : X}

def Runs (P : Job Q X) (f : Q → ℝ) (x : X) (a : Toss X) :=
  ∀ᵐ t ∂seedLaw, P.RunsLE f (x,t) (a.bit (x,t)) (a.cost (x,t))

namespace Toss

def win (a : Toss X) (x : X) := seedLaw.real {t | a.bit (x,t) = true}
def M (a : Toss X) (x : X) (u v : ℝ) :=
  ∫⁻ t, price u v (a.cost (x,t)) (a.bit (x,t)) ∂seedLaw

theorem bit_m (a : Toss X) (x : X) : Measurable (fun t => a.bit (x,t)) :=
  a.mb.comp (measurable_const.prodMk measurable_id)
theorem cost_m (a : Toss X) (x : X) : Measurable (fun t => a.cost (x,t)) :=
  a.mc.comp (measurable_const.prodMk measurable_id)
theorem event_m (a : Toss X) (x : X) : MeasurableSet {t | a.bit (x,t) = true} :=
  a.bit_m x (measurableSet_singleton true)
theorem paid_m (a : Toss X) (x : X) (u v : ℝ) :
    Measurable (fun t => price u v (a.cost (x,t)) (a.bit (x,t))) := by
  simpa only [Function.comp_def] using
    (measurable_of_countable (fun p : ℕ × Bool => price u v p.1 p.2)).comp
      ((a.cost_m x).prodMk (a.bit_m x))
theorem win_flag (a : Toss X) (x : X) :
    (∫⁻ t, flag (a.bit (x,t) = true) ∂seedLaw) = ENNReal.ofReal (a.win x) := by
  rw [flag_integral (a.event_m x),win,ofReal_measureReal]
theorem win_nonneg (a : Toss X) (x : X) : 0 ≤ a.win x := measureReal_nonneg
theorem win_le (a : Toss X) (x : X) : a.win x ≤ 1 := measureReal_le_one

theorem M_mono (a : Toss X) (x : X) {u u' v v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') :
    a.M x u v ≤ a.M x u' v' := by
  refine lintegral_mono fun t => ?_
  unfold price
  refine mul_le_mul' (xp_mono (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))) ?_
  cases a.bit (x,t)
  · exact le_rfl
  · exact xp_mono hv

theorem M_bonus (a : Toss X) (x : X) (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    a.M x u v ≤ a.M x u 0 * xp v := by
  rw [M, M,← lintegral_mul_const' _ _ (xp_ne_top _)]
  refine lintegral_mono fun t => ?_
  rw [price_zero,price]
  refine mul_le_mul' le_rfl ?_
  cases a.bit (x,t)
  · exact xp_one hv
  · exact le_rfl

end Toss

variable {Ω : Type} [MeasurableSpace Ω]

def encode (μ : Measure Ω) [IsProbabilityMeasure μ] [StandardBorelSpace Ω]
    (b : X × Ω → Bool) (c : X × Ω → ℕ) (hb : Measurable b) (hc : Measurable c) :
    Toss X where
  bit t := b (t.1,Program.decode μ t.2)
  cost t := c (t.1,Program.decode μ t.2)
  mb := hb.comp (measurable_fst.prodMk ((Program.decode_measurable μ).comp measurable_snd))
  mc := hc.comp (measurable_fst.prodMk ((Program.decode_measurable μ).comp measurable_snd))

def encodeCode (μ : Measure Ω) [IsProbabilityMeasure μ] [StandardBorelSpace Ω]
    (p : Program Q (X × Ω) Bool) : Job Q X :=
  p.pre (fun t => (t.1,Program.decode μ t.2))
    (measurable_fst.prodMk ((Program.decode_measurable μ).comp measurable_snd))

section
variable {μ : Measure Ω} [IsProbabilityMeasure μ] [StandardBorelSpace Ω]
  {b : X × Ω → Bool} {c : X × Ω → ℕ} {hb : Measurable b} {hc : Measurable c}

theorem encode_runs {p : Program Q (X × Ω) Bool}
    (h : ∀ᵐ r ∂μ, p.RunsLE f (x,r) (b (x,r)) (c (x,r))) :
    Runs (encodeCode μ p) f x (encode μ b c hb hc) :=
  (Program.decode_law μ).quasiMeasurePreserving.ae h

end

theorem encode_win (μ : Measure Ω) [IsProbabilityMeasure μ] [StandardBorelSpace Ω]
    (b : X × Ω → Bool) (c : X × Ω → ℕ) (hb : Measurable b) (hc : Measurable c) (x : X) :
    ENNReal.ofReal ((encode μ b c hb hc).win x) =
      ∫⁻ r, flag (b (x,r) = true) ∂μ := by
  rw [← Toss.win_flag]
  exact (Program.decode_law μ).lintegral_comp
    (flag_m ((hb.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton true)))

theorem encode_M (μ : Measure Ω) [IsProbabilityMeasure μ] [StandardBorelSpace Ω]
    (b : X × Ω → Bool) (c : X × Ω → ℕ) (hb : Measurable b) (hc : Measurable c) (x : X)
    (u v : ℝ) :
    (encode μ b c hb hc).M x u v = ∫⁻ r, price u v (c (x,r)) (b (x,r)) ∂μ := by
  have m : Measurable (fun r => (c (x,r),b (x,r))) :=
    (hc.prodMk hb).comp (measurable_const.prodMk measurable_id)
  exact (Program.decode_law μ).lintegral_comp
    ((measurable_of_countable (fun p : ℕ × Bool => price u v p.1 p.2)).comp m)

end GaussianTilts.Latency.Bounded
