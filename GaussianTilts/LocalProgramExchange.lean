module

public import GaussianTilts.LocalProgramForward

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Exchange uses just four scalar queries. Both values of the latent
argument are already known when these four queries are issued. -/

open Allocation
open scoped Classical

variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]
  {oracle : Program A (X × Space d × β) ℝ} {draw : Program A (X × Space d × T) β}
  {f : A → ℝ} {ν : Measure β} {μ : Measure T} {l : X → Space d → β → ℝ}
  {δ ξ r B : ℝ}
namespace Compile
variable (oracle δ)

abbrev ExchangeInput (X : Type*) (d : ℕ) (β : Type*) := X × Pair d × β × β

def exchange (i j : ℕ) : Program A (ExchangeInput X d β) ℝ :=
  let pv := fun z : ExchangeInput X d β => (z.1,initialCenter z.2.1 i j,z.2.2.1)
  let qv := fun z : ExchangeInput X d β => (z.1,center z.2.1 i j,z.2.2.1)
  let pw := fun z : ExchangeInput X d β => (z.1,initialCenter z.2.1 i j,z.2.2.2)
  let qw := fun z : ExchangeInput X d β => (z.1,center z.2.1 i j,z.2.2.2)
  have hp : Measurable (fun z : ExchangeInput X d β => initialCenter z.2.1 i j) :=
    (initialCenter_cont i j).measurable.comp measurable_snd.fst
  have hq : Measurable (fun z : ExchangeInput X d β => center z.2.1 i j) :=
    (center_cont i j).measurable.comp measurable_snd.fst
  let left := (oracle.pre pv (measurable_fst.prodMk (hp.prodMk measurable_snd.snd.fst))).pair
    (oracle.pre qv (measurable_fst.prodMk (hq.prodMk measurable_snd.snd.fst)))
  let right := (oracle.pre qw (measurable_fst.prodMk (hq.prodMk measurable_snd.snd.snd))).pair
    (oracle.pre pw (measurable_fst.prodMk (hp.prodMk measurable_snd.snd.snd)))
  (left.pair right).post (fun z => Real.exp (z.1.1-z.1.2+z.2.1-z.2.2-2))
    ((((measurable_fst.fst.sub measurable_fst.snd).add measurable_snd.fst).sub
      measurable_snd.snd).sub measurable_const).exp

abbrev TailInput (X : Type*) (d : ℕ) (β T : Type*) :=
  X × Pair d × β × ℝ × TailTape d T

def tailLatentInput (i j : ℕ) (z : TailInput X d β T) :=
  (z.1,initialCenter z.2.1 i j,z.2.2.2.2.1)
def exchangeInput (z : TailInput X d β T × β) : ExchangeInput X d β :=
  (z.1.1,z.1.2.1,z.1.2.2.1,z.2)
def tailSearchInput (z : TailInput X d β T) : SearchInput X d β :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2.2.2.2)

theorem tailLatentInput_measurable (i j : ℕ) :
    Measurable (tailLatentInput (X := X) (d := d) (β := β) (T := T) i j) :=
  measurable_fst.prodMk (((initialCenter_cont i j).measurable.comp
    measurable_snd.fst).prodMk measurable_snd.snd.snd.snd.fst)

theorem exchangeInput_measurable :
    Measurable (exchangeInput (X := X) (d := d) (β := β) (T := T)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    (measurable_fst.snd.snd.fst.prodMk measurable_snd))

theorem tailSearchInput_measurable :
    Measurable (tailSearchInput (X := X) (d := d) (β := β) (T := T)) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.snd.snd.snd))

def report (p : Pair d) (s : ℝ) (success : Prop) : Result (Space d) :=
  if success then .inr (p.1,s) else .inl ()

theorem report_measurable {U : Type*} [MeasurableSpace U] {p : U → Pair d}
    {s : U → ℝ} {test : U → Prop} (hp : Measurable p) (hs : Measurable s)
    (ht : MeasurableSet {x | test x}) :
    Measurable (fun x => report (p x) (s x) (test x)) :=
  Measurable.ite ht (measurable_inr.comp (hp.fst.prodMk hs)) measurable_const

def tailResult (i : ℕ) (z : TailInput X d β T × ℝ × ℕ) :=
  report z.1.2.1 z.1.2.2.2.1
    (inside z.1.2.1 ∧ z.1.2.2.2.2.2.1 ∈ Set.Ioc 0 z.2.1 ∧ z.2.2 = i)

theorem tailResult_measurable (i : ℕ) :
    Measurable (tailResult (X := X) (d := d) (β := β) (T := T) i) :=
  report_measurable measurable_fst.snd.fst measurable_fst.snd.snd.snd.fst
    ((measurable_fst.snd.fst (inside_measurable d)).inter
      ((retention_measurable measurable_snd.fst measurable_fst.snd.snd.snd.snd.snd.fst).inter
        (measurable_snd.snd (measurableSet_singleton i))))

variable (draw)

def tailTrial (i j : ℕ) : Program A (TailInput X d β T) (Result (Space d)) :=
  let coin := (draw.pre (tailLatentInput i j) (tailLatentInput_measurable i j)).bind
    ((exchange oracle i j).pre exchangeInput exchangeInput_measurable)
  let check := (search oracle δ i j (i+1) 0).pre tailSearchInput tailSearchInput_measurable
  (coin.pair check).map (tailResult i) (tailResult_measurable i)

omit [MeasurableSpace X] in
theorem tailResult_eq (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (x : X) (p : Pair d) (v : β) (s : ℝ) (t : TailTape d T) :
    tailResult i ((x,p,v,s,t),exchangeAt l i j p v (D.draw (initialCenter p i j) t.1),
      min (firstStop l δ p i j v t.2.2) (i+1)) =
      report p s (t ∈ D.tailEvent l δ i j p v) := by
  have he (n : ℕ) : min n (i+1) = i ↔ n = i := by omega
  simp only [tailResult,Source.tailEvent,stopEvent,Set.mem_ofPred_eq,he]

end Compile

open Compile
namespace Request
variable [Nonempty A] (D : Request oracle draw f ν μ l δ ξ r B)
include D

theorem runs_exchange (i j : ℕ) (x : X) (p : Pair d) (v w : β) :
    (exchange oracle i j).RunsLE f (x,p,v,w) (exchangeAt (l x) i j p v w) 4 := by
  let u := initialCenter p i j
  let z := center p i j
  unfold exchange
  refine Program.RunsLE.post
    (y := ((l x u v,l x z v),l x z w,l x u w))
    (g := fun a : (ℝ × ℝ) × ℝ × ℝ => Real.exp (a.1.1-a.1.2+a.2.1-a.2.2-2)) ?_
    ((((measurable_fst.fst.sub measurable_fst.snd).add measurable_snd.fst).sub
      measurable_snd.snd).sub measurable_const).exp
  refine Program.RunsLE.pair (n := 2) (m := 2)
    (Program.RunsLE.pair (n := 1) (m := 1) ?_ ?_)
    (Program.RunsLE.pair (n := 1) (m := 1) ?_ ?_)
  · exact D.runsOracle x u v
  · exact D.runsOracle x z v
  · exact D.runsOracle x z w
  · exact D.runsOracle x u w

theorem runs_tailTrial (i j : ℕ) (x : X) (p : Pair d) (v : β) (s : ℝ) (t : TailTape d T)
    (hr : (x,initialCenter p i j,t.1) ∈ D.ready) :
    (tailTrial oracle draw δ i j).RunsLE f (x,p,v,s,t)
      (report p s (t ∈ (D.source x).tailEvent (l x) δ i j p v))
      ((D.source x).work (initialCenter p i j) t.1 + 4 + (i+1)*(2*rows i)) := by
  let u := initialCenter p i j
  let w := (D.source x).draw u t.1
  let a := exchangeAt (l x) i j p v w
  let n := min (firstStop (l x) δ p i j v t.2.2) (i+1)
  rw [← tailResult_eq _ _ _ _ _ x]
  unfold tailTrial
  refine Program.RunsLE.map (y := (a,n)) ?_ (tailResult_measurable i)
  refine Program.RunsLE.pair (n := (D.source x).work u t.1 + 4) (m := (i+1)*(2*rows i))
    (Program.RunsLE.bind (y := w) (n := (D.source x).work u t.1) (m := 4) ?_ ?_) ?_
  · exact D.runsDraw x u t.1 hr
  · exact D.runs_exchange i j x p v w
  · refine Program.RunsLE.pre tailSearchInput_measurable ?_
    exact D.runs_check i j x p v t.2.2

end Request
end GaussianTilts.Local
