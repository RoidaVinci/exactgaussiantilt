module

public import GaussianTilts.LatencyTransfer
public import GaussianTilts.PaperMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Search Lip Corrector Correction)
open Paper.Search (H base seed q)
open Bounded

namespace High
variable {d K : ℕ} {S : Search d} {f : E d → ℝ} {L B a c η C : ℝ}
    {A : Corrector d} {D : S.Law f L B a c K}

abbrev Pre := ℝ × ℝ
abbrev preLaw := seed.prod seed
abbrev Context (d : ℕ) := Pre × (Site d × Bool)

def enabled (d : ℕ) := {t : Context d | t.2.2=true}

theorem enabled_m (d : ℕ) : MeasurableSet (enabled d) :=
  measurable_snd.snd (measurableSet_singleton true)

def attach (A : Corrector d) : Program (E d) (Context d) (Bid d) :=
  (A.toProgram.pre (fun p => (p.2.1,p.1.2))
    (measurable_snd.fst.prodMk measurable_fst.snd)).map
    (fun p => .inr (p.1.2.1.1,p.2))
    (measurable_inr.comp (measurable_fst.snd.fst.fst.prodMk measurable_snd))

def skip (d : ℕ) : Program (E d) (Context d) (Bid d) :=
  Program.pure (E d) (fun _ => .inl ()) measurable_const

def proposal (S : Search d) (A : Corrector d) : Proposal d Pre :=
  (S.reverse.toProgram.pre Prod.fst measurable_fst).bind
    (Program.branch _ (enabled_m d) (attach A) (skip d))

def index (D : S.Law f L B a c K) (t : Pre) := (point D t.1,t.2)

theorem index_m (D : S.Law f L B a c K) : Measurable (index D) :=
  ((point_m D).comp measurable_fst).prodMk measurable_snd

def present (D : S.Law f L B a c K) : Set Pre := Prod.fst ⁻¹' success D

theorem present_m (D : S.Law f L B a c K) : MeasurableSet (present D) :=
  measurable_fst (success_m D)

def extra (R : Correction A D η C) :=
  (present D).indicator (fun t => R.work (index D t))

theorem extra_m (R : Correction A D η C) : Measurable (extra R) :=
  (R.mw.comp (index_m D)).indicator (present_m D)

def basic (R : Correction A D η C) : Attempt d Pre where
  ok := present D
  out := fun t => (point D t.1).1
  work := fun t => D.work t.1 + extra R t
  mo := present_m D
  my := ((point_m D).comp measurable_fst).fst
  mw := (D.hmW.comp measurable_fst).add (extra_m R)

theorem ready (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f) :
    ∀ᵐ t ∂preLaw, t ∈ present D →
      A.toProgram.RunsLE f (index D t) (R.value (index D t)) (R.work (index D t)) := by
  have hm := A.raw.checkedLE_measurable ((Paper.lip_iff hL).mp hf).measurable R.mv R.mw
  have hs : MeasurableSet {t | t ∈ present D →
      A.raw.CheckedLE f (index D t) (R.value (index D t)) (R.work (index D t))} := by
    simp only [imp_iff_not_or]
    exact (present_m D).compl.union ((index_m D) hm)
  have he : ∀ᵐ t ∂preLaw, t ∈ present D →
      A.raw.CheckedLE f (index D t) (R.value (index D t)) (R.work (index D t)) := by
    refine (Measure.ae_prod_iff_ae_ae hs).mpr ?_
    filter_upwards [in_high D hL hf] with u hu
    by_cases h : u ∈ success D
    · filter_upwards [R.runs (point D u) (hu h)] with v hv
      exact fun _ => Paper.Routine.toProgram_checkedLE hv
    · exact Eventually.of_forall fun _ hv => (h hv).elim
  exact he.mono fun _ ht h => (ht h).clean

theorem offers (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f) :
    (basic R).offers (R.value ∘ index D) (proposal S A) preLaw f := by
  filter_upwards [ready R hL hf] with t ht
  have hs := Program.RunsLE.pre measurable_fst (w:=t)
    (Paper.Routine.toProgram_runsLE (D.reverse t.1))
  refine hs.bind ?_
  change (Program.branch _ (enabled_m d) (attach A) (skip d)).RunsLE f (t,D.R t.1)
    (Program.answer (present D) (fun y => ((point D y.1).1,R.value (index D y))) t)
    ((present D).indicator (fun t => R.work (index D t)) t)
  by_cases h : t ∈ present D
  · rw [Program.answer,ite_eq_left h,indicator_of_mem h]
    have hr : (attach A).RunsLE f (t,D.R t.1)
        (.inr ((point D t.1).1,R.value (index D t))) (R.work (index D t)) :=
      (Program.RunsLE.pre (measurable_snd.fst.prodMk measurable_fst.snd) (w:=(t,D.R t.1))
        (ht h)).map (measurable_inr.comp (measurable_fst.snd.fst.fst.prodMk measurable_snd))
    obtain ⟨n,hn,hr⟩ := hr
    exact ⟨n,hn,hr.branch_true (enabled_m d) (skip d) h⟩
  · rw [Program.answer,ite_eq_right h,indicator_of_notMem h]
    exact (Program.Runs.branch_false (enabled_m d) (attach A) h
      (Program.runs_pure (E d) f measurable_const (t,D.R t.1))).le

abbrev Tape := Pre × unitInterval
abbrev law := preLaw.prod (volume : Measure unitInterval)

def trial (S : Search d) (A : Corrector d) := Attempt.accept (proposal S A) 5

def record (R : Correction A D η C) :=
  (basic R).thin _ (R.mv.comp (index_m D)) 5

theorem executes (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f) :
    (record R).executes (trial S A) law f :=
  Attempt.thin_exec (offers R hL hf) _ 5

end High

end GaussianTilts.Latency
