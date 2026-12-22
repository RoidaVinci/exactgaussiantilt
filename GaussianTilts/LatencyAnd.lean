module

public import GaussianTilts.LatencyMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

/-! Conditional composition executes the second draw only if the first is positive. -/
variable {Q X : Type} [MeasurableSpace Q] [MeasurableSpace X]
    {f : Q → ℝ} {x : X} {a b : Toss X} {P R : Job Q X}

abbrev seeds := seedLaw.prod seedLaw
abbrev Pair (X : Type) := X × ℝ × ℝ

def left (p : Pair X) := (p.1,p.2.1)
def right (p : Pair X) := (p.1,p.2.2)
theorem left_m : Measurable (left (X:=X)) := measurable_fst.prodMk measurable_snd.fst
theorem right_m : Measurable (right (X:=X)) := measurable_fst.prodMk measurable_snd.snd

def second (R : Job Q X) : Program Q (Pair X × Bool) Bool :=
  Program.branch {p | p.2 = true} (measurable_snd (measurableSet_singleton _))
    (R.pre (fun p => right p.1) (right_m.comp measurable_fst))
    (Program.pure Q (fun _ => false) measurable_const)

def both (P R : Job Q X) : Job Q X :=
  encodeCode seeds ((P.pre left left_m).bind (second R))

def stop (Q X : Type) [MeasurableSpace Q] [MeasurableSpace X] : Job Q X :=
  Program.pure Q (fun _ => false) measurable_const

namespace Toss

def empty (X : Type) [MeasurableSpace X] : Toss X :=
  ⟨fun _ => false, fun _ => 0, measurable_const, measurable_const⟩
@[simp] theorem win_empty (x : X) : (empty X).win x = 0 := by simp [win,empty]
@[simp] theorem M_empty (x : X) (u v : ℝ) : (empty X).M x u v = 1 := by
  simp [M,empty,price]

def pairBit (a b : Toss X) (p : Pair X) := a.bit (left p) && b.bit (right p)
def pairCost (a b : Toss X) (p : Pair X) :=
  a.cost (left p) + if a.bit (left p) then b.cost (right p) else 0

theorem pairBit_m (a b : Toss X) : Measurable (a.pairBit b) :=
  (measurable_of_countable (fun p : Bool × Bool => p.1 && p.2)).comp
    ((a.mb.comp left_m).prodMk (b.mb.comp right_m))
theorem pairCost_m (a b : Toss X) : Measurable (a.pairCost b) :=
  (a.mc.comp left_m).add (Measurable.ite ((a.mb.comp left_m) (measurableSet_singleton true))
    (b.mc.comp right_m) measurable_const)

def both (a b : Toss X) := encode seeds (a.pairBit b) (a.pairCost b) (a.pairBit_m b) (a.pairCost_m b)

theorem both_win (a b : Toss X) (x : X) : (a.both b).win x = a.win x * b.win x := by
  apply (ENNReal.ofReal_eq_ofReal_iff (win_nonneg _ _)
    (mul_nonneg (win_nonneg _ _) (win_nonneg _ _))).mp
  have hm : Measurable (fun p : ℝ × ℝ => flag (a.pairBit b (x,p) = true)) :=
    flag_m (((a.pairBit_m b).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton true))
  rw [both, encode_win, lintegral_prod _ hm.aemeasurable, ENNReal.ofReal_mul (win_nonneg _ _)]
  simp only [pairBit,left,right,Bool.and_eq_true,flag_and]
  simp_rw [flag_mul_integral,b.win_flag]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,a.win_flag]

theorem both_M (a b : Toss X) (x : X) (u v : ℝ) :
    (a.both b).M x u v =
      ∫⁻ s, xp (u*a.cost (x,s)) * (if a.bit (x,s) then b.M x u v else 1) ∂seedLaw := by
  have hm : Measurable (fun p : ℝ × ℝ => price u v (a.pairCost b (x,p)) (a.pairBit b (x,p))) := by
    simpa only [Function.comp_def,id_eq] using
      (measurable_of_countable (fun p : ℕ × Bool => price u v p.1 p.2)).comp
        (((a.pairCost_m b).prodMk (a.pairBit_m b)).comp
          ((measurable_const (a:=x)).prodMk (measurable_id : Measurable (id : ℝ × ℝ → _))))
  rw [both,encode_M,lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun s => ?_
  by_cases hs : a.bit (x,s) = true
  · simp only [pairCost,pairBit,price,left,right,hs,ite_true,Bool.true_and,
      Nat.cast_add,mul_add,← xp_mul, mul_assoc]
    exact lintegral_const_mul' _ _ (xp_ne_top _)
  · simp [pairCost,pairBit,price,left,right,hs]

theorem both_le (a b : Toss X) (x : X) (u v : ℝ) {w : ℝ} (hw : b.M x u v ≤ xp w) :
    (a.both b).M x u v ≤ a.M x u w := by
  rw [both_M]
  refine lintegral_mono fun t => mul_le_mul' le_rfl ?_
  cases a.bit (x,t)
  · exact le_rfl
  · exact hw

theorem both_fixed (a b : Toss X) (x : X) (u v : ℝ) {d : ℝ}
    (hd : ∀ t, u*a.cost (x,t) ≤ d) :
    (a.both b).M x u v ≤ xp d * (1+ENNReal.ofReal (a.win x)*b.M x u v) := by
  rw [both_M,← a.win_flag]
  have h : (∫⁻ s, xp d * (1 + flag (a.bit (x,s) = true)*b.M x u v) ∂seedLaw) =
      xp d * (1 + (∫⁻ s, flag (a.bit (x,s) = true) ∂seedLaw)*b.M x u v) := by
    rw [lintegral_const_mul' _ _ (xp_ne_top _),lintegral_add_left measurable_const,
      lintegral_mul_const _ (flag_m (a.event_m _)),lintegral_const,measure_univ,mul_one]
  rw [← h]
  refine lintegral_mono fun t => mul_le_mul' (xp_mono (hd t)) ?_
  by_cases ht : a.bit (x,t) = true <;> simp [ht,flag]

end Toss

theorem stop_runs [Nonempty Q] (f : Q → ℝ) (x : X) :
    Runs (stop Q X) f x (Toss.empty X) :=
  Eventually.of_forall fun t => (Program.runs_pure Q f (measurable_const (a:=false)) (x,t)).le

theorem second_runs [Nonempty Q] {t : Pair X}
    (hb : R.RunsLE f (right t) (b.bit (right t)) (b.cost (right t))) :
    (second R).RunsLE f (t,a.bit (left t)) (a.pairBit b t)
      (if a.bit (left t) then b.cost (right t) else 0) := by
  cases h : a.bit (left t)
  · simp only [Toss.pairBit,h,Bool.false_and,Bool.false_eq_true,ite_false]
    apply Program.Runs.le
    exact Program.Runs.branch_false _ _ (by simp)
      (Program.runs_pure Q f measurable_const _)
  · simp only [Toss.pairBit,h,Bool.true_and,ite_true]
    obtain ⟨k,hk,hh⟩ := hb
    exact ⟨k,hk,Program.Runs.branch_true _ _ rfl hh⟩

theorem both_runs [Nonempty Q] (ha : Runs P f x a) (hb : Runs R f x b) :
    Runs (both P R) f x (a.both b) := by
  refine encode_runs ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ha,
    measurePreserving_snd.quasiMeasurePreserving.ae hb] with t u v
  have h : (P.pre left left_m).RunsLE f (x,t) (a.bit (left (x,t))) (a.cost (left (x,t))) := u
  exact h.bind (second_runs (a:=a) (b:=b) (t:=(x,t)) v)

end GaussianTilts.Latency.Bounded
