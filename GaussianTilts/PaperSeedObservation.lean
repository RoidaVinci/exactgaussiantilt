module

public import GaussianTilts.PaperSeedEncoding
public import GaussianTilts.PaperRoutineProof

@[expose] public section

open MeasureTheory Set
open scoped ENNReal GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Seed

variable {Ω Q Y : Type} [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace Y]
  [Nonempty Q] [Nonempty Y]

omit [Nonempty Q] in
/-- A single encoding of the seed works simultaneously at all query counts. -/
theorem factor [StandardBorelSpace Q] [StandardBorelSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Routine Q Ω Y) :
    ∃ (A : Algorithm Q Y) (e : Ω → A.Ω), MeasurePreserving e μ A.μ ∧
      (∀ n t h, A.action n (e t,h) = P.action n (t,h)) := by
  choose a ha b hb he using fun n => action (P.valid n)
  let u : Ω → ℕ → Bits := fun w n => a n w
  have hu : Measurable u := Measurable.of_eval ha
  let A : Algorithm Q Y := {
    Ω := ℕ → Bits, μ := μ.map u
    probability := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
    action n t := b n (t.1 n,t.2)
    valid n := (hb n).comp (((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd) }
  exact ⟨A,u,⟨hu,rfl⟩,fun n t h => (congrFun (he n) (t,h)).symm⟩

def routine (A : Algorithm Q Y) : Routine Q A.Ω Y := ⟨A.action,A.valid⟩

variable {A : Algorithm Q Y} {f : Q → ℝ} {x : A.Ω} {y : Y} {n : ℕ}

omit [Nonempty Y] in
theorem ends_of_checked (h : (routine A).raw.Checked f x y n) : A.EndsAt f x y n := by
  let p := (routine A).raw
  let q : Fin n → Q := fun i => Program.next (p.view f i x)
  have hx (i : ℕ) (hi : i < n) :
      p.view f i x = .inl (q ⟨i,hi⟩) := by
    obtain ⟨z,hz⟩ := h.1 i hi
    change p.view f i x = .inl (Program.next (p.view f i x))
    rw [← hz]
    rfl
  have he (i : ℕ) (hi : i ≤ n) :
      (fun j : Fin i => p.history f i x j.val) =
      (fun j : Fin i => f (q ⟨j.val,j.isLt.trans_le hi⟩)) := by
    funext j
    rw [Program.history_eq,ite_eq_left j.isLt]
  refine ⟨q,fun i => ?_,?_⟩
  · have hv := hx i i.isLt
    change Sum.elim Sum.inl (fun v => Sum.inr (i.val,v))
      (A.action i.val (x,fun j => p.history f i.val x j.val)) = _ at hv
    rw [he _ i.isLt.le] at hv
    cases hk : A.action i.val (x,fun j => f (q ⟨j.val,j.isLt.trans i.isLt⟩)) with
    | inl z =>
      rw [hk] at hv
      exact congrArg Sum.inl (Sum.inl.inj hv)
    | inr v => rw [hk] at hv; contradiction
  · have hv := h.2
    change Sum.elim Sum.inl (fun v => Sum.inr (n,v))
      (A.action n (x,fun j => p.history f n x j.val)) = Sum.inr (n,y) at hv
    have e : (fun j : Fin n => p.history f n x j.val) = f ∘ q := he n le_rfl
    rw [e] at hv
    cases hk : A.action n (x,f ∘ q) with
    | inl z => rw [hk] at hv; contradiction
    | inr v =>
      rw [hk] at hv
      exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj hv)).2

def returns (A : Algorithm Q Y) (f : Q → ℝ) (x : A.Ω) (n : ℕ) :=
  (routine A).raw.view f n x ∈ Set.range Sum.inr

omit [Nonempty Y] in
theorem returns_measurable (A : Algorithm Q Y) (hf : Measurable f) (n : ℕ) :
    MeasurableSet {x | returns A f x n} :=
  measurableSet_range_inr.preimage ((routine A).raw.view_measurable hf n)

omit [Nonempty Y] in
theorem end_exists (A : Algorithm Q Y) (f : Q → ℝ) (x : A.Ω) :
    ∃ n, returns A f x n ∨ ¬ ∃ m, returns A f x m := by
  by_cases h : ∃ m, returns A f x m
  · exact ⟨h.choose,Or.inl h.choose_spec⟩
  · exact ⟨0,Or.inr h⟩

open Classical in
def count (A : Algorithm Q Y) (f : Q → ℝ) (x : A.Ω) := Nat.find (end_exists A f x)

omit [Nonempty Y] in
theorem count_measurable (A : Algorithm Q Y) (hf : Measurable f) :
    Measurable (count A f) := by
  classical
  have hm : MeasurableSet {x | ∃ m, returns A f x m} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion (returns_measurable A hf)
  exact measurable_find (end_exists A f) fun n =>
    (returns_measurable A hf n).union hm.compl

def output (A : Algorithm Q Y) (f : Q → ℝ) (x : A.Ω) :=
  Sum.elim (fun _ => Classical.choice ‹Nonempty Y›) Prod.snd
    ((routine A).raw.view f (count A f x) x)

theorem output_measurable (A : Algorithm Q Y) (hf : Measurable f) :
    Measurable (output A f) := by
  have h : Measurable (fun z : A.Ω × ℕ => (routine A).raw.view f z.2 z.1) :=
    measurable_from_prod_countable_left fun n => (routine A).raw.view_measurable hf n
  exact (measurable_const.sumElim measurable_snd).comp
    (h.comp (measurable_id.prodMk (count_measurable A hf)))

theorem extract (h : A.EndsAt f x y n) :
    output A f x = y ∧ count A f x = n := by
  classical
  have hc := Routine.checked (A := routine A) h
  have hr : returns A f x n := ⟨(n,y),hc.2.symm⟩
  have hn : count A f x = n := by
    refine le_antisymm (Nat.find_min' (end_exists A f x) (Or.inl hr)) (le_of_not_gt ?_)
    intro he
    have h' : returns A f x (count A f x) :=
      (Nat.find_spec (end_exists A f x)).resolve_right (not_not_intro ⟨n,hr⟩)
    obtain ⟨w,hw⟩ := h'
    obtain ⟨z,hz⟩ := hc.1 _ he
    have hbad := hw.trans hz.symm
    contradiction
  refine ⟨?_,hn⟩
  rw [output,hn,hc.2]
  rfl

end GaussianTilts.Paper.Seed
