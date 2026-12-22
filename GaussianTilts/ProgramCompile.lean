module

public import GaussianTilts.ProgramBound

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! The compiler asks the programmed point at every pending prefix. No
oracle-dependent choice of random tape or policy is used in the compiler. -/

namespace Program
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {Y : Type} [MeasurableSpace Y]
  [Nonempty Y] (p : Program (Space d) X Y)

def inspect (u : ℝ → X) (n : ℕ) (s : State) := p.call (u s.1) n s.2

omit [Nonempty Y] in
theorem measurable_inspect {u : ℝ → X} (hu : Measurable u) (n : ℕ) :
    Measurable (p.inspect u n) :=
  p.measurable_call (hu.comp measurable_fst) measurable_const measurable_snd

def policy (u : ℝ → X) (hu : Measurable u) : Policy d Y where
  point n s := Sum.elim id (fun _ => 0) (p.inspect u n s)
  report n s := Sum.elim (fun _ => Classical.choice ‹Nonempty Y›) Prod.snd (p.inspect u n s)
  stop n s := p.inspect u n s ∈ Set.range Sum.inr
  measurable_point n := (measurable_id.sumElim measurable_const).comp (p.measurable_inspect hu n)
  measurable_report n := ((measurable_const (a := Classical.choice ‹Nonempty Y›)).sumElim measurable_snd).comp (p.measurable_inspect hu n)
  measurable_stop n := measurableSet_range_inr.preimage (p.measurable_inspect hu n)

variable {p} {f : Space d → ℝ} {u : ℝ → X} {t : ℝ} {y : Y} {n : ℕ}

private theorem agrees_policy {q : ℕ → Space d} (hu : Measurable u)
    (hq : ∀ i < n, ∀ h, Agrees f q i h → p.call (u t) i h = .inl (q i))
    (i : ℕ) (hi : i ≤ n) : Agrees f q i ((p.policy u hu).hist f t i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j hj
    have he := hq j (hj.trans_le hi) _ (ih j hj (hj.le.trans hi))
    have hm : (p.policy u hu).probe f t j = q j :=
      congrArg (Sum.elim id (fun _ => (0 : Space d))) he
    rw [Policy.hist_eq, ite_eq_left hj, hm]

theorem Runs.policy (hp : p.Runs f (u t) y n) (hu : Measurable u) :
    (p.policy u hu).Terminates f t ∧
    (p.policy u hu).out f t = y ∧ (p.policy u hu).count f t = n := by
  obtain ⟨q,hq,hd⟩ := hp
  have ha := agrees_policy hu hq
  have he := hd n le_rfl _ (ha n le_rfl)
  have hn : (p.policy u hu).done f t n := ⟨(n,y), he.symm⟩
  have ht : (p.policy u hu).Terminates f t := ⟨n,hn⟩
  have hc : (p.policy u hu).count f t = n := by
    refine le_antisymm (Policy.count_le _ f t hn) (le_of_not_gt fun h => ?_)
    obtain ⟨v,hv⟩ := Policy.done_count _ f t ht
    have hne := hv.trans (hq _ h _ (ha _ h.le))
    contradiction
  refine ⟨ht,?_,hc⟩
  rw [Policy.out, hc]
  exact congrArg (Sum.elim (fun _ => Classical.choice ‹Nonempty Y›) Prod.snd) he

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def compile (p : Program (Space d) X Y) (μ : Measure X) [IsProbabilityMeasure μ] : Policy d Y :=
  p.policy (decode μ) (decode_measurable μ)

theorem Runs.compile (hp : p.Runs f (decode μ t) y n) :
    (p.compile μ).Terminates f t ∧
    (p.compile μ).out f t = y ∧ (p.compile μ).count f t = n :=
  hp.policy (decode_measurable μ)

theorem RunsLE.compile (hp : p.RunsLE f (decode μ t) y n) :
    (p.compile μ).Terminates f t ∧
    (p.compile μ).out f t = y ∧ (p.compile μ).count f t ≤ n := by
  obtain ⟨m,hm,hp⟩ := hp
  obtain ⟨ht,ho,hc⟩ := hp.compile
  exact ⟨ht,ho,hc.trans_le hm⟩

variable {g : X → Y} {c : X → ℕ}

theorem compile_ae (h : ∀ᵐ x ∂μ, p.RunsLE f x (g x) (c x)) :
    ∀ᵐ t ∂seedLaw, (p.compile μ).Terminates f t ∧
      (p.compile μ).out f t = g (decode μ t) ∧ (p.compile μ).count f t ≤ c (decode μ t) := by
  filter_upwards [(decode_law μ).quasiMeasurePreserving.ae h] with t ht
  exact ht.compile

theorem compile_terminates (h : ∀ᵐ x ∂μ, p.RunsLE f x (g x) (c x)) :
    ∀ᵐ t ∂seedLaw, (p.compile μ).Terminates f t :=
  (compile_ae h).mono fun _ ht => ht.1

theorem compile_law (h : ∀ᵐ x ∂μ, p.RunsLE f x (g x) (c x)) (hg : Measurable g) :
    seedLaw.map ((p.compile μ).out f) = μ.map g := by
  have he : (p.compile μ).out f =ᵐ[seedLaw] g ∘ decode μ :=
    (compile_ae h).mono fun _ ht => ht.2.1
  rw [Measure.map_congr he,← Measure.map_map hg (decode_measurable μ),(decode_law μ).map_eq]

theorem compile_cost (h : ∀ᵐ x ∂μ, p.RunsLE f x (g x) (c x))
    (hc : Measurable c) (r : ℝ) (hf : Measurable f) :
    (p.compile μ).cost r f ≤ eLpNorm (fun x => (c x : ℝ)) (ENNReal.ofReal r) μ := by
  have hm : Measurable (fun x => (c x : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc
  have he : eLpNorm (fun x => (c x : ℝ)) (ENNReal.ofReal r) μ =
      eLpNorm ((fun x => (c x:ℝ)) ∘ decode μ) (ENNReal.ofReal r) seedLaw := by
    refine Eq.trans ?_ (eLpNorm_map_measure hm.aestronglyMeasurable
      (decode_measurable μ).aemeasurable)
    rw [(decode_law μ).map_eq]
  rw [he]
  have hn : Measurable fun t => ((p.compile μ).count f t : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp ((p.compile μ).count_measurable hf)
  refine eLpNorm_mono_ae hn.aestronglyMeasurable ?_
  filter_upwards [compile_ae h] with t ht
  simpa using ht.2.2

theorem compile_exact (h : ∀ᵐ x ∂μ, p.Runs f x (g x) (c x))
    (hg : Measurable g) (hc : Measurable c) :
    (∀ᵐ t ∂seedLaw, (p.compile μ).Terminates f t) ∧
    seedLaw.map ((p.compile μ).out f) = μ.map g ∧
    (∀ r : ℝ, (p.compile μ).cost r f =
      eLpNorm (fun x => (c x : ℝ)) (ENNReal.ofReal r) μ) := by
  have hle := h.mono (fun x hx => hx.le)
  refine ⟨compile_terminates hle,compile_law hle hg,fun r => ?_⟩
  have hm : Measurable (fun x => (c x : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc
  have he : (fun t => ((p.compile μ).count f t : ℝ)) =ᵐ[seedLaw]
      (fun x => (c x:ℝ)) ∘ decode μ := by
    filter_upwards [(decode_law μ).quasiMeasurePreserving.ae h] with t ht
    exact congrArg Nat.cast ht.compile.2.2
  rw [Policy.cost,eLpNorm_congr_ae he,← eLpNorm_map_measure
    hm.aestronglyMeasurable (decode_measurable μ).aemeasurable,(decode_law μ).map_eq]

end Program

end GaussianTilts
