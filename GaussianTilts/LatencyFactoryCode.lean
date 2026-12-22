module

public import GaussianTilts.LatencyFactoryBase

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

open Paper.BlockCoin (Tape ones)
open Program (RunsLE)

abbrev Phase := ℕ ⊕ Bool
abbrev BlockIn (X : Type) := X × FactoryTape
abbrev PhaseIn (X : Type) := BlockIn X × ℕ

variable {X Q : Type} [MeasurableSpace X] [MeasurableSpace Q]
    {f : Q → ℝ} {P : Job Q X} {a : Toss X} {x : X} {t : Blocks}

def advance (r : ℕ → unitInterval) (b j : ℕ) (u : unitInterval) : Phase :=
  if j ≤ b+1 then .inr (if 0 < j ∧ u ≤ r b then true else false) else .inl j

theorem advance_m (r : ℕ → unitInterval) (b : ℕ) :
    Measurable (Function.uncurry (advance r b)) := by
  refine measurable_from_prod_countable_right fun j => ?_
  by_cases hj : j ≤ b+1
  · simp only [Function.uncurry_apply_pair,advance,hj,ite_true]
    by_cases hp : 0 < j
    · simp only [hp,true_and]
      exact measurable_inr.comp (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    · simp only [hp,false_and,ite_false]
      exact measurable_const
  · simp only [Function.uncurry_apply_pair,advance,hj,ite_false]
    exact measurable_const

def value (n : ℕ) (r : ℕ → unitInterval) (b : ℕ) (p : PhaseIn X × (Fin n → Bool)) :=
  advance r b (p.1.2 + ∑ i, (p.2 i).toNat) p.1.1.2.2

theorem value_m (n : ℕ) (r : ℕ → unitInterval) (b : ℕ) :
    Measurable (value (X:=X) n r b) := by
  have hm : Measurable (fun p : PhaseIn X × (Fin n → Bool) =>
      p.1.2 + ∑ i, (p.2 i).toNat) :=
    measurable_fst.snd.add ((measurable_of_countable
      (fun q : Fin n → Bool => ∑ i, (q i).toNat)).comp measurable_snd)
  exact (advance_m r b).comp (hm.prodMk measurable_fst.fst.snd.snd)

def start (Q X : Type) [MeasurableSpace Q] [MeasurableSpace X] : Program Q (BlockIn X) Phase :=
  Program.pure Q (fun _ => Sum.inl 0) measurable_const

def device (P : Job Q X) (n b : ℕ) (i : Fin n) : Program Q (PhaseIn X) Bool :=
  P.pre (fun p => (p.1.1,p.1.2.1 (n*b+i.val)))
    (measurable_fst.fst.prodMk ((measurable_pi_apply _).comp measurable_fst.snd.fst))

def step (P : Job Q X) (n : ℕ) (r : ℕ → unitInterval) (b : ℕ) : Program Q (PhaseIn X) Phase :=
  (Program.collect (device P n b)).map (value n r b) (value_m n r b)

variable [Nonempty Q]

def factory (P : Job Q X) (A : ℝ) (hA : 1 ≤ A) : Job Q X :=
  encodeCode factoryLaw (Program.iterateUntil (start Q X) (step P (size A) (scale A hA)))

theorem plus (g : ℕ → ℕ) (n b : ℕ) :
    (∑ i ∈ Finset.range (n*(b+1)), g i) =
    (∑ i ∈ Finset.range (n*b), g i) + ∑ i : Fin n, g (n*b+i.val) := by
  rw [Nat.mul_succ,Finset.sum_range_add,← Fin.sum_univ_eq_sum_range (fun i => g (n*b+i))]

def Ready (P : Job Q X) (f : Q → ℝ) (x : X) (a : Toss X) (t : Blocks) :=
  ∀ i, P.RunsLE f (x,t i) (a.bit (x,t i)) (a.cost (x,t i))

theorem step_runs (h : Ready P f x a t) (n : ℕ) (r : ℕ → unitInterval)
    (u : unitInterval) (b : ℕ) :
    (step P n r b).RunsLE f ((x,t,u),ones (a.bits x t) (n*b))
      (advance r b (ones (a.bits x t) (n*(b+1))) u)
      (∑ i : Fin n, a.cost (x,t (n*b+i.val))) := by
  let y := fun i : Fin n => a.bit (x,t (n*b+i.val))
  let w := fun i : Fin n => a.cost (x,t (n*b+i.val))
  have hs (i : Fin n) : (device P n b i).RunsLE f ((x,t,u),ones (a.bits x t) (n*b))
      (y i) (w i) := h _
  have hr := (Program.runsLE_collect (p:=device P n b) (y:=y) (w:=w) hs).map
    (value_m n r b)
  have he : ones (a.bits x t) (n*(b+1)) = ones (a.bits x t) (n*b) + ∑ i, (y i).toNat :=
    plus (fun i => (a.bits x t i).toNat) n b
  rw [he]
  exact hr

theorem before (h : Ready P f x a t) (n : ℕ) (r : ℕ → unitInterval)
    (u : unitInterval) (b : ℕ) (hs : ∀ i < b, i+1 < ones (a.bits x t) (n*(i+1))) :
    (Program.unroll (start Q X) (step P n r) b).RunsLE f (x,t,u)
      (.inl (ones (a.bits x t) (n*b))) (a.length x t (n*b)) := by
  induction b with
  | zero =>
    simp only [mul_zero,ones,Toss.length, Finset.range_zero, Finset.sum_empty]
    exact (Program.runs_pure Q f measurable_const _).le
  | succ b ih =>
    have w := step_runs h n r u b
    rw [advance,ite_eq_right (not_le.mpr (hs b (Nat.lt_succ_self _)))] at w
    have v : (Program.advance (step P n r) b).RunsLE f ((x,t,u),.inl (ones (a.bits x t) (n*b)))
        (.inl (ones (a.bits x t) (n*(b+1)))) (∑ i : Fin n, a.cost (x,t (n*b+i.val))) := w
    rw [Toss.length,plus]
    exact (ih fun i hi => hs i (by omega)).bind v

theorem finish_runs (h : Ready P f x a t) (n : ℕ) (r : ℕ → unitInterval)
    (u : unitInterval) (hstop : a.bits x t ∈ halted n) :
    (Program.iterateUntil (start Q X) (step P n r)).RunsLE f (x,t,u)
      (a.factoryBit n r (x,t,u)) (a.factoryCost n (x,t,u)) := by
  let b := endBlock n (a.bits x t)
  have hs : a.bits x t ∈ Paper.BlockCoin.stop n b := endBlock_spec hstop
  have w := step_runs h n r u b
  have he : advance r b (ones (a.bits x t) (n*(b+1))) u =
      Sum.inr (a.factoryBit n r (x,t,u)) := by
    rw [advance,ite_eq_left hs.1]
    simp only [Toss.factoryBit,Toss.bundle,returns_iff hs]
  rw [he] at w
  have v : (Program.advance (step P n r) b).RunsLE f ((x,t,u),.inl (ones (a.bits x t) (n*b)))
      (.inr (a.factoryBit n r (x,t,u))) (∑ i : Fin n, a.cost (x,t (n*b+i.val))) := w
  change (Program.iterateUntil _ _).RunsLE f _ _ (a.length x t (n*(b+1)))
  rw [Toss.length,plus]
  exact Program.runsLE_until (n:=b+1) (init:=start Q X) (step:=step P n r)
    ((before h n r u b hs.2).bind v)

theorem factory_runs (h : Runs P f x a) (A : ℝ) (hA : 1 ≤ A)
    (hp : a.win x ≤ 1/(100*(size A:ℝ))) :
    Runs (factory P A hA) f x (a.factory A hA) := by
  have hready : ∀ᵐ t ∂stream, Ready P f x a t :=
    ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw) i).quasiMeasurePreserving.ae
      (show ∀ᵐ u ∂seedLaw, P.RunsLE f (x,u) (a.bit (x,u)) (a.cost (x,u)) from h)
  refine encode_runs ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hready,
    measurePreserving_fst.quasiMeasurePreserving.ae (a.halt_ae x hA hp)] with p u v
  exact finish_runs u _ _ p.2 v

end GaussianTilts.Latency.Bounded
