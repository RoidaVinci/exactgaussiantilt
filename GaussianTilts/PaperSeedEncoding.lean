module

public import GaussianTilts.Statements
public import GaussianTilts.ProgramBorel
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

/-! Every event in the product sigma-field uses countably many events
of the first factor. Encode these events by bits, then factor the action
through their values and its ordinary input. -/

open MeasureTheory MeasurableSpace Set
noncomputable section
namespace GaussianTilts.Paper.Seed

abbrev Bits := ℕ → Bool

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

def pack (a : ℕ → Ω → Bits) (w : Ω) : Bits :=
  fun n => a n.unpair.1 w n.unpair.2

def row (i : ℕ) (b : Bits) : Bits := fun j => b (Nat.pair i j)

omit [MeasurableSpace Ω] in
theorem row_pack (a : ℕ → Ω → Bits) (w : Ω) (i : ℕ) :
    row i (pack a w) = a i w := by
  funext j
  simp [row,pack]

theorem row_measurable (i : ℕ) : Measurable (row i) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem pack_measurable {a : ℕ → Ω → Bits} (ha : ∀ i, Measurable (a i)) :
    Measurable (pack a) :=
  Measurable.of_eval fun i => (ha i.unpair.1).eval

def encode (a : Ω → Bits) (p : Ω × X) := (a p.1,p.2)

theorem event {s : Set (Ω × X)} (hs : MeasurableSet s) :
    ∃ a : Ω → Bits, Measurable a ∧ ∃ t : Set (Bits × X), MeasurableSet t ∧ encode a ⁻¹' t = s := by
  classical
  change MeasurableSet[MeasurableSpace.comap Prod.fst ‹MeasurableSpace Ω› ⊔
    MeasurableSpace.comap Prod.snd ‹MeasurableSpace X›] s at hs
  have hgen := (MeasurableSpace.measurableSet_sup (m₁ := MeasurableSpace.comap Prod.fst ‹MeasurableSpace Ω›)
    (m₂ := MeasurableSpace.comap Prod.snd ‹MeasurableSpace X›)).mp hs
  clear hs
  induction hgen with
  | basic u hu =>
    rcases hu with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · let a : Ω → Bits := fun w _ => if w ∈ v then true else false
      refine ⟨a, Measurable.of_eval fun i => Measurable.ite hv measurable_const measurable_const,
        {p | p.1 0 = true}, (measurableSet_eq_fun (by exact (measurable_pi_apply (0:ℕ)).comp measurable_fst) measurable_const), ?_⟩
      ext p
      simp [encode,a]
    · exact ⟨fun _ _ => false,measurable_const,Prod.snd ⁻¹' v,measurable_snd hv,rfl⟩
  | empty =>
    exact ⟨fun _ _ => false,measurable_const,∅,MeasurableSet.empty,rfl⟩
  | compl u _ ih =>
    obtain ⟨a,ha,t,ht,rfl⟩ := ih
    exact ⟨a,ha,tᶜ,ht.compl,rfl⟩
  | iUnion s _ ih =>
    choose a ha t ht he using ih
    let b := fun (i : ℕ) (z : Bits × X) => (row i z.1,z.2)
    have hb (i : ℕ) : Measurable (b i) :=
      ((row_measurable i).comp measurable_fst).prodMk measurable_snd
    refine ⟨pack a,pack_measurable ha,⋃ i, b i ⁻¹' t i,
      MeasurableSet.iUnion (fun i => hb i (ht i)),?_⟩
    rw [preimage_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← he i,preimage_preimage]
    have e : b i ∘ (encode (X := X) (pack a)) = encode (a i) := by
      funext z
      simp [b, encode, row_pack]
    change (b i ∘ encode (pack a)) ⁻¹' t i = _
    rw [e]

theorem action [Nonempty Y] [StandardBorelSpace Y] {g : Ω × X → Y}
    (hg : Measurable g) :
    ∃ a : Ω → Bits, Measurable a ∧ ∃ b : Bits × X → Y, Measurable b ∧ g = b ∘ encode a := by
  have h (i : ℕ) := event (hg (measurableSet_natGeneratingSequence (α := Y) i))
  choose a ha t ht he using h
  let c := encode (X := X) (pack a)
  refine ⟨pack a,pack_measurable ha,?_⟩
  have hcomp : Measurable[MeasurableSpace.comap c inferInstance] g := by
    apply Measurable.of_le_map
    rw [← generateFrom_natGeneratingSequence Y]
    refine generateFrom_le ?_
    rintro _ ⟨i,rfl⟩
    let b := fun z : Bits × X => (row i z.1,z.2)
    have hb : Measurable b :=
      ((row_measurable i).comp measurable_fst).prodMk measurable_snd
    have eq : b ∘ c = encode (a i) := by
      funext z
      simp [c,b,encode,row_pack]
    refine ⟨b ⁻¹' t i,hb (ht i),?_⟩
    change (b ∘ c) ⁻¹' t i = _
    rw [eq,he]
  exact hcomp.exists_eq_measurable_comp

end GaussianTilts.Paper.Seed
