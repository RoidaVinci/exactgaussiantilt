module

public import GaussianTilts.LocalPaper

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The unprojected record. It retains the chosen interval and level,
the pair, the shared latent value, the actual fresh signs and columns V,
and the entire independent test tape. The unused future tests can then
be forgotten. Only the reverse branch label, auxiliary exchange draw
and private coins are discarded. -/

open scoped Classical
namespace Full
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
  {Ω : Type*} [MeasurableSpace Ω]

abbrev Slice (d i : ℕ) (β : Type*) := ℕ × Joint d (rows i) β × Tests d
abbrev Record (d : ℕ) (β : Type*) := Pair d ⊕ (Σ i, Slice d i β)

def wrap (i j : ℕ) (x : Joint d (rows i) β) (a : Tests d) : Record d β :=
  .inr ⟨i,j,x,a⟩

def makeJoint (p : Pair d) (i j : ℕ) (v : β) (w : Fresh d i) : Joint d (rows i) β :=
  (p,v,w.1,fresh (angle d i j) p w.1 w.2)

def atLevel (p : Pair d) (i j : ℕ) (v : β) (a : Tests d) (b : Sheets d) :=
  wrap i j (makeJoint p i j v (sheetAt b i)) a

def select (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (j : ℕ)
    (v : β) (a : Tests d) (b : Sheets d) :=
  let i := firstStop l δ p (lastLevel d) j v a
  atLevel p i (pathIndex (lastLevel d) j i) v a b

def inner (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (p : Pair d) (t : InteriorTape d T) :=
  select l δ p t.1 (D.point p t) t.2.2.1 t.2.2.2

def forward (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (x : Space d × ForwardTape d T) : Record d β :=
  let p := (x.1,x.2.1)
  if inside p then inner D l δ p x.2.2 else .inl p

def branch (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (i : ℕ) (t : BranchTape d i T) :=
  wrap i t.1 (D.branchJoint l δ i t) (tailOf t).2.2

def reverse (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ) : ReverseTape d T → Record d β :=
  Sum.elim Sum.inl (fun x => branch D l δ x.1 x.2)

def pair : Record d β → Pair d :=
  Sum.elim id (fun x => x.2.2.1.1)

def value (l : Space d → β → ℝ) (δ : ℝ) : Record d β → ℝ :=
  Sum.elim broadScore (fun x => jointScore l δ x.1 x.2.1 x.2.2.1)

theorem wrap_measurable (i : ℕ) {j : Ω → ℕ} {x : Ω → Joint d (rows i) β}
    {a : Ω → Tests d} (hj : Measurable j) (hx : Measurable x) (ha : Measurable a) :
    Measurable (fun z => wrap i (j z) (x z) (a z)) :=
  measurable_inr.comp ((Program.sigma_embedding (fun i => Slice d i β) i).measurable.comp
    (hj.prodMk (hx.prodMk ha)))

theorem makeJoint_measurable (i j : ℕ) {p : Ω → Pair d} {v : Ω → β} {w : Ω → Fresh d i}
    (hp : Measurable p) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun z => makeJoint (p z) i j (v z) (w z)) :=
  hp.prodMk (hv.prodMk (hw.fst.prodMk ((fresh_measurable (angle d i j)).comp
    (f := fun z => (p z,w z)) (hp.prodMk hw))))

theorem atLevel_measurable (i j : ℕ) {p : Ω → Pair d} {v : Ω → β}
    {a : Ω → Tests d} {b : Ω → Sheets d} (hp : Measurable p)
    (hv : Measurable v) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => atLevel (p z) i j (v z) (a z) (b z)) :=
  wrap_measurable i measurable_const (makeJoint_measurable i j hp hv
    ((sheetAt_measurable d i).comp hb)) ha

theorem select_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    {p : Ω → Pair d} {j : Ω → ℕ} {v : Ω → β} {a : Ω → Tests d} {b : Ω → Sheets d}
    (hp : Measurable p) (hj : Measurable j) (hv : Measurable v)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => select l δ (p z) (j z) (v z) (a z) (b z)) := by
  refine indexed (f := fun i z => atLevel (p z) i (pathIndex (lastLevel d) (j z) i)
    (v z) (a z) (b z)) (firstStop_measurable hl δ _ hp hj hv ha) (fun i => ?_)
  exact indexed (f := fun k z => atLevel (p z) i (pathIndex (lastLevel d) k i)
    (v z) (a z) (b z)) hj (fun k => atLevel_measurable i _ hp hv ha hb)

theorem inner_measurable (D : Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    {p : Ω → Pair d} {t : Ω → InteriorTape d T} (hp : Measurable p) (ht : Measurable t) :
    Measurable (fun z => inner D l δ (p z) (t z)) :=
  select_measurable hl δ hp ht.fst (D.point_measurable hp ht) ht.snd.snd.fst ht.snd.snd.snd

theorem forward_measurable (D : Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (forward D l δ) := by
  have hp : Measurable (fun x : Space d × ForwardTape d T => (x.1,x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  exact Measurable.ite (hp (inside_measurable d)) (inner_measurable D hl δ hp measurable_snd.snd)
    (measurable_inl.comp hp)

theorem branch_measurable (D : Source d β T) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (i : ℕ) : Measurable (branch D l δ i) :=
  wrap_measurable i measurable_fst (D.branchJoint_measurable hl δ i)
    measurable_snd.snd.snd.snd.snd.snd.snd

theorem reverse_measurable (D : Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (reverse D l δ) :=
  measurable_reverse measurable_inl (branch_measurable D hl δ)

theorem record_measurable {Y : Type*} [MeasurableSpace Y] {f : Record d β → Y}
    (h₁ : Measurable fun p => f (.inl p))
    (h₂ : ∀ i, Measurable fun x : Slice d i β => f (wrap i x.1 x.2.1 x.2.2)) :
    Measurable f := by
  have h : Measurable (fun x : Σ i, Slice d i β => f (.inr x)) :=
    fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun i => h₂ i hs
  exact h₁.sumElim h

theorem pair_measurable : Measurable (pair (d := d) (β := β)) :=
  record_measurable measurable_id (fun _ => measurable_snd.fst.fst)

theorem value_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (value l δ) :=
  record_measurable (f := value l δ) broadScore_measurable (fun i =>
    measurable_from_prod_countable_right (fun j =>
      (jointScore_measurable hl δ i j).comp
        (f := fun z : Joint d (rows i) β × Tests d => z.1) measurable_fst))

theorem forward_pair (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (x : Space d × ForwardTape d T) : pair (forward D l δ x) = (x.1,x.2.1) := by
  simp only [forward]
  split <;> rfl

theorem forward_value (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (x : Space d × ForwardTape d T) :
    value l δ (forward D l δ x) = D.forwardScore l δ x.1 x.2 := by
  simp only [forward,Source.forwardScore]
  split <;> rfl

theorem reverse_pair (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ) (x : ReverseTape d T) :
    pair (reverse D l δ x) = D.reversePair l δ x := by
  cases x <;> rfl

theorem reverse_value (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ) (x : ReverseTape d T) :
    value l δ (reverse D l δ x) = D.reverseScore l δ x := by
  cases x <;> rfl

end Full
end GaussianTilts.Local
