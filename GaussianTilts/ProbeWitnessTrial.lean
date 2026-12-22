module

public import GaussianTilts.ProbeWitnessPrefix

@[expose] public section

/-! The first trial making a query, before any screening or sign selection. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.First

open Arc Allocation.Restart

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

abbrev Entry (d : ℕ) := Start.Tape d (Forward d) (Reverse d)
abbrev Trial (p : Plan) (d : ℕ) := Try.Tape p d (Forward d) (Reverse d)

variable {p : Plan} {d : ℕ}

scoped instance tagMeasurable : MeasurableSpace (Option ℕ) := ⊤
scoped instance tagSingleton : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => trivial⟩

def active : Entry d → Bool := Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true))

def live (p : Plan) (d : ℕ) : Set (Trial p d) := {v | active v.1 = true}

theorem live_m (p : Plan) (d : ℕ) : MeasurableSet (live p d) := by
  have h : Measurable (active (d := d)) :=
    measurable_const.sumElim (measurable_const.sumElim measurable_const)
  exact (h.comp measurable_fst) (measurableSet_singleton true)

def level : Entry d → Option ℕ :=
  Sum.elim (fun _ => none) (unfoldTags none (fun i _ _ => some i))

theorem level_m (d : ℕ) : Measurable (level (d := d)) :=
  measurable_const.sumElim (unfoldTags_meas _ (fun _ _ => measurable_const))

def block (i : ℕ) : Entry d → Panel d i :=
  Sum.elim (fun _ => 0) (unfoldTags 0 (fun k _ w =>
    if h : k = i then h ▸ markedPanel k w else 0))

theorem block_m (d i : ℕ) : Measurable (block (d := d) i) := by
  refine measurable_const.sumElim (unfoldTags_meas _ (fun k _ => ?_))
  by_cases h : k = i
  · subst k
    simpa only [dite_true] using (markedPanel_meas (d := d) i)
  · simp only [dite_eq_right h]
    exact measurable_const

theorem block_put (i : ℕ) (b : Bool) (w : Branch d i) :
    block i (.inr (put i b w)) = markedPanel i w := by
  unfold block
  rw [Sum.elim_inr,unfold_put]
  simp only [dite_true]

theorem level_put (i : ℕ) (b : Bool) (w : Branch d i) :
    level (.inr (put i b w)) = some i := by cases b <;> rfl

theorem padded (hp : p.Valid) (v : Trial p d) (hv : v ∉ live p d) (j : ℕ) (h : Replies) :
    (Try.program hp (primitives d)).call v j h = .inr (0,.inl ()) := by
  rcases v with ⟨a|(_|a),u⟩
  · exact (hv rfl).elim
  · rfl
  · exact (hv rfl).elim

theorem trial_query (hp : p.Valid) (i : ℕ) (b : Bool) (w : Branch d i)
    (u : p.Ticket (Forward d)) (j : Fin (size fast i)) (h : Replies) :
    (Try.program hp (primitives d)).call (.inr (put i b w),u) j.val h =
      .inl (request i j (markedPanel i w)) := by
  apply bind_query
  change ((primitives d).reverse.post _ (Start.fromReverse_m d)).call (put i b w) j.val h = _
  apply post_query
  cases b
  · exact leaf_query i false w j h
  · exact leaf_query i true w j h

theorem level_query (hp : p.Valid) (i : ℕ) (v : Trial p d) (hv : level v.1 = some i)
    (j : Fin (size fast i)) (h : Replies) :
    (Try.program hp (primitives d)).call v j.val h = .inl (request i j (block i v.1)) := by
  rcases v with ⟨a|(_|⟨k,w|w⟩),u⟩
  · contradiction
  · contradiction
  · change some k = some i at hv
    obtain rfl := Option.some.inj hv
    rw [show block k (.inr (.inr ⟨k,.inl w⟩)) = _ from block_put k false w]
    exact trial_query hp k false w u j h
  · change some k = some i at hv
    obtain rfl := Option.some.inj hv
    rw [show block k (.inr (.inr ⟨k,.inr w⟩)) = _ from block_put k true w]
    exact trial_query hp k true w u j h

theorem live_first (hp : p.Valid) (v : Trial p d) (hv : v ∈ live p d) (h : Replies) :
    ∃ a, (Try.program hp (primitives d)).call v 0 h = .inl a ∧
      probeTag (.inl a) = level v.1 := by
  cases he : level v.1 with
  | some i =>
    let j : Fin (size fast i) := ⟨0,by unfold size halfCount; omega⟩
    exact ⟨_,level_query hp i v he j h,rfl⟩
  | none =>
    rcases v with ⟨a|(_|⟨k,w|w⟩),u⟩
    · obtain ⟨x,hx⟩ := ordinary_query hp a h
      refine ⟨.inl x,?_,rfl⟩
      apply bind_query
      exact hx
    · contradiction
    · contradiction
    · contradiction

def first (t : ℕ → Trial p d) : Entry d := report (live p d) Prod.fst t

theorem first_m (p : Plan) (d : ℕ) : Measurable (first (p:=p) (d:=d)) :=
  report_measurable (live_m p d) measurable_fst

theorem first_query (hp : p.Valid) (t : ℕ → Trial p d) (ht : t ∈ stops (live p d))
    (h : Replies) : ∃ a, (Try.program hp (primitives d)).repeatTrials.call t 0 h = .inl a ∧
      probeTag (.inl a) = level (first t) := by
  obtain ⟨a,ha,he⟩ := live_first hp _ (hit_index ht).2 h
  exact ⟨a,repeat_query (fun i hi => padded hp (t i) ((hit_index ht).1 i hi)) ha,he⟩

theorem first_block (hp : p.Valid) (t : ℕ → Trial p d) (ht : t ∈ stops (live p d))
    (i : ℕ) (hi : level (first t) = some i) (j : Fin (size fast i)) (h : Replies) :
    (Try.program hp (primitives d)).repeatTrials.call t j.val h =
      .inl (request i j (block i (first t))) :=
  repeat_query (n := index (live p d) t) (fun k hk => padded hp (t k) ((hit_index ht).1 k hk))
    (level_query hp i _ hi j h)

end GaussianTilts.Paper.Balanced.Wrapper.First
