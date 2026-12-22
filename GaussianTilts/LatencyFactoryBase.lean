module

public import GaussianTilts.LatencyMoment
public import GaussianTilts.LatencyCoin

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

open Paper.BlockCoin (Tape ones win)

abbrev Blocks := ℕ → ℝ
abbrev stream := Measure.infinitePi (fun _ : ℕ => seedLaw)
abbrev FactoryTape := Blocks × unitInterval
abbrev factoryLaw := stream.prod (volume : Measure unitInterval)

def size (A : ℝ) := ⌈10^5 * A⌉₊
def scale (A : ℝ) (hA : 1 ≤ A) : ℕ → unitInterval := (Paper.lemma27 A hA).choose

def halted (n : ℕ) := ⋃ b, Paper.BlockCoin.stop n b
theorem halted_m (n : ℕ) : MeasurableSet (halted n) :=
  MeasurableSet.iUnion (Coin.stop_measurable n)

theorem total (n : ℕ) (x : Tape) : ∃ b, x ∈ Paper.BlockCoin.stop n b ∨ x ∉ halted n := by
  by_cases h : x ∈ halted n
  · obtain ⟨b,hb⟩ := mem_iUnion.mp h
    exact ⟨b,Or.inl hb⟩
  exact ⟨0,Or.inr h⟩

open scoped Classical in
def endBlock (n : ℕ) (x : Tape) := Nat.find (total n x)
theorem endBlock_m (n : ℕ) : Measurable (endBlock n) := by
  classical
  exact measurable_find (total n) fun b =>
    (Coin.stop_measurable n b).union (halted_m n).compl
theorem endBlock_spec {n : ℕ} {x : Tape} (h : x ∈ halted n) :
    x ∈ Paper.BlockCoin.stop n (endBlock n x) := by
  classical
  exact (Nat.find_spec (total n x)).resolve_right (not_not_intro h)

def returns (n : ℕ) (r : ℕ → unitInterval) := ⋃ b, win n r b
theorem returns_m (n : ℕ) (r : ℕ → unitInterval) : MeasurableSet (returns n r) :=
  MeasurableSet.iUnion (fun i => Coin.win_measurable n i r)

theorem returns_iff {n : ℕ} {x : Tape} {b : ℕ} (h : x ∈ Paper.BlockCoin.stop n b)
    (r : ℕ → unitInterval) (u : unitInterval) :
    (x,u) ∈ returns n r ↔ 0 < ones x (n*(b+1)) ∧ u ≤ r b := by
  constructor
  · intro h'
    obtain ⟨j,hj⟩ := mem_iUnion.mp h'
    have e : j = b := by
      by_contra he
      exact disjoint_left.mp (Coin.stop_disjoint n he) hj.1.1 h
    subst j
    exact ⟨hj.1.2,hj.2⟩
  · exact fun hh => mem_iUnion.mpr ⟨b,⟨h,hh.1⟩,hh.2⟩

theorem sum_prob {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : ℕ → Set Ω} (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hm : ∀ i, MeasurableSet (D i)) {p : ℝ} (h : HasSum (fun i => μ.real (D i)) p) :
    μ.real (⋃ i, D i) = p := by
  rw [measureReal_def,measure_iUnion hd hm,ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _]
  exact h.tsum_eq

theorem factory_spec {A : ℝ} (hA : 1 ≤ A)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (hp : μ.real {true} ≤ 1/(100*(size A:ℝ))) :
    (∀ᵐ x ∂Coin.tosses μ, x ∈ halted (size A)) ∧
    ((Coin.tosses μ).prod volume).real (returns (size A) (scale A hA)) =
      A * μ.real {true} / (1 - 2 * μ.real {true}) := by
  have h := (Paper.lemma27 A hA).choose_spec.2.2.2 μ hp
  constructor
  · have e : (Coin.tosses μ).real (halted (size A)) = 1 :=
      sum_prob _ (Coin.stop_disjoint _) (Coin.stop_measurable _) h.1
    rw [ae_iff]
    change Coin.tosses μ (halted (size A))ᶜ = 0
    rw [measure_compl (halted_m _) (measure_ne_top _ _),measure_univ,
      ← ofReal_measureReal (measure_ne_top _ _),e,ENNReal.ofReal_one,tsub_self]
  · refine sum_prob _ ?_ (fun i => Coin.win_measurable _ i _) h.2
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp
      (Coin.stop_disjoint _ hij) hi.1.1 hj.1.1

variable {X : Type} [MeasurableSpace X]

namespace Toss

def bits (a : Toss X) (x : X) (t : Blocks) : Tape := fun i => a.bit (x,t i)
def length (a : Toss X) (x : X) (t : Blocks) (k : ℕ) :=
  ∑ i ∈ Finset.range k, a.cost (x,t i)
def blockCost (a : Toss X) (n : ℕ) (x : X) (t : Blocks) :=
  a.length x t (n * (endBlock n (a.bits x t) + 1))
def bundle (a : Toss X) (x : X) (t : FactoryTape) := (a.bits x t.1,t.2)
def law (a : Toss X) (x : X) := seedLaw.map (fun u => a.bit (x,u))

theorem law_preserves (a : Toss X) (x : X) :
    MeasurePreserving (fun u => a.bit (x,u)) seedLaw (a.law x) :=
  ⟨a.bit_m x,rfl⟩
instance (a : Toss X) (x : X) : IsProbabilityMeasure (a.law x) :=
  ⟨by rw [law, Measure.map_apply (a.bit_m x) MeasurableSet.univ, preimage_univ, measure_univ]⟩
theorem law_true (a : Toss X) (x : X) : (a.law x).real {true} = a.win x :=
  ((a.law_preserves x).measureReal_preimage (measurableSet_singleton true).nullMeasurableSet).symm

theorem bits_m (a : Toss X) : Measurable (Function.uncurry a.bits) :=
  Measurable.of_eval fun i => a.mb.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
theorem bundle_m (a : Toss X) : Measurable (Function.uncurry a.bundle) :=
  (a.bits_m.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
theorem bits_law (a : Toss X) (x : X) : MeasurePreserving (a.bits x) stream (Coin.tosses (a.law x)) :=
  ⟨a.bits_m.comp (measurable_const.prodMk measurable_id),
    Measure.infinitePi_map_pi _ (f:=fun _ t => a.bit (x,t)) (fun _ => a.bit_m x)⟩
theorem bundle_law (a : Toss X) (x : X) :
    MeasurePreserving (a.bundle x) factoryLaw ((Coin.tosses (a.law x)).prod volume) :=
  (a.bits_law x).prod (MeasurePreserving.id _)

theorem length_m (a : Toss X) (k : ℕ) : Measurable (fun p : X × Blocks => a.length p.1 p.2 k) :=
  Finset.measurable_sum _ (f:=fun (i : ℕ) (p : X × Blocks) => a.cost (p.1,p.2 i)) fun i _ =>
    a.mc.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem blockCost_m (a : Toss X) (n : ℕ) : Measurable (Function.uncurry (a.blockCost n)) := by
  have hm : Measurable (fun p : ℕ × X × Blocks => a.length p.2.1 p.2.2 (n*(p.1+1))) :=
    measurable_from_prod_countable_right fun k => a.length_m (n*(k+1))
  have w := a.bits_m
  unfold Function.uncurry at w
  unfold Function.uncurry blockCost
  simpa only [Function.comp_def,id_eq] using hm.comp (((endBlock_m n).comp w).prodMk measurable_id)

open scoped Classical in
def factoryBit (a : Toss X) (n : ℕ) (r : ℕ → unitInterval) (p : X × FactoryTape) :=
  if a.bundle p.1 p.2 ∈ returns n r then true else false
def factoryCost (a : Toss X) (n : ℕ) (p : X × FactoryTape) := a.blockCost n p.1 p.2.1

theorem factoryBit_m (a : Toss X) (n : ℕ) (r : ℕ → unitInterval) :
    Measurable (a.factoryBit n r) := by
  classical
  unfold factoryBit
  exact Measurable.ite (a.bundle_m (returns_m n r)) measurable_const measurable_const
theorem factoryCost_m (a : Toss X) (n : ℕ) : Measurable (a.factoryCost n) := by
  have h := a.blockCost_m n
  unfold Function.uncurry at h
  unfold factoryCost
  have hm : Measurable (fun p : X × FactoryTape => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  simpa only [Function.comp_def] using h.comp hm

def factory (a : Toss X) (A : ℝ) (hA : 1 ≤ A) : Toss X :=
  encode factoryLaw (a.factoryBit (size A) (scale A hA)) (a.factoryCost (size A))
    (a.factoryBit_m _ _) (a.factoryCost_m _)

theorem halt_ae (a : Toss X) (x : X) {A : ℝ} (hA : 1 ≤ A)
    (hp : a.win x ≤ 1/(100*(size A:ℝ))) :
    ∀ᵐ t ∂stream, a.bits x t ∈ halted (size A) :=
  (a.bits_law x).quasiMeasurePreserving.ae
    (factory_spec hA (a.law x) (by rwa [a.law_true])).1

theorem factory_win (a : Toss X) (x : X) (A : ℝ) (hA : 1 ≤ A)
    (hp : a.win x ≤ 1/(100*(size A:ℝ))) :
    (a.factory A hA).win x = A*a.win x/(1-2*a.win x) := by
  have h := (factory_spec hA (a.law x) (by rwa [a.law_true])).2
  rw [a.law_true,← (a.bundle_law x).measureReal_preimage
    (returns_m _ _).nullMeasurableSet] at h
  have hm := (a.bundle_law x).measurable (returns_m (size A) (scale A hA))
  rw [← (Program.decode_law factoryLaw).measureReal_preimage hm.nullMeasurableSet] at h
  refine Eq.trans ?_ h
  unfold win
  apply congrArg seedLaw.real
  ext u
  simp [factory,encode,factoryBit]
end Toss

end GaussianTilts.Latency.Bounded
