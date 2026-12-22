module

public import GaussianTilts.LatencyThin
public import GaussianTilts.LatencyPairMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Lip Search)
open Paper.Search (H base)
open Bounded

namespace Low
variable {d : ℕ} {L B : ℝ} {f : E d → ℝ}

def basic (hL : 0 ≤ L) (hf : Lip L f) (B : ℝ) : Attempt d (Site d) where
  ok := (Search.high L B f)ᶜ
  out := Prod.fst
  work := fun _ => 2
  mo := (high_m hL hf B).compl
  my := measurable_fst
  mw := measurable_const

def rule (L B : ℝ) (z : Site d × (ℝ × ℝ)) : Bid d :=
  Program.answer {w | ¬ B*(max 1 L)^2 < w.2.1 - w.2.2}
    (fun w : Site d × (ℝ × ℝ) => (w.1.1,exp (w.2.1-w.2.2))) z

theorem rule_m (d : ℕ) (L B : ℝ) : Measurable (rule (d:=d) L B) :=
  Program.answer_measurable
    (measurableSet_lt measurable_const (measurable_snd.fst.sub measurable_snd.snd)).compl
    (measurable_fst.fst.prodMk ((measurable_snd.fst.sub measurable_snd.snd).exp))

def proposal (d : ℕ) (L B : ℝ) : Proposal d (Site d) :=
  ((Program.query Prod.fst measurable_fst).pair
    (Program.query Prod.snd measurable_snd)).map (rule L B) (rule_m d L B)

theorem offers (hL : 0 ≤ L) (hf : Lip L f) (B : ℝ) :
    (basic hL hf B).offers (fun z => exp (H f z)) (proposal d L B) (base d) f := by
  apply Eventually.of_forall
  intro z
  exact (((Program.runs_query f measurable_fst z).pair
    (Program.runs_query f measurable_snd z)).map (rule_m d L B)).le

abbrev Tape (d : ℕ) := Site d × unitInterval
abbrev law (d : ℕ) := (base d).prod (volume : Measure unitInterval)

def trial (d : ℕ) (L B : ℝ) :=
  Attempt.accept (proposal d L B) (exp (B*(max 1 L)^2))

def record (hL : 0 ≤ L) (hf : Lip L f) (B : ℝ) :=
  (basic hL hf B).thin _ (H_m hL hf).exp (exp (B*(max 1 L)^2))

theorem executes (hL : 0 ≤ L) (hf : Lip L f) (B : ℝ) :
    (record hL hf B).executes (trial d L B) (law d) f :=
  Attempt.thin_exec (offers hL hf B) (H_m hL hf).exp _

theorem cost (hL : 0 ≤ L) (hf : Lip L f) (B u : ℝ) :
    (record hL hf B).cost (law d) u = xp (u*2) := by
  rw [record,law,Attempt.thin_cost]
  simp [Attempt.cost,Retry.charge,basic]

theorem accepted (hL : 0 ≤ L) (hf : Lip L f) (B : ℝ) {S : Set (E d)}
    (hS : MeasurableSet S) :
    xp (B*(max 1 L)^2) * law d ((record hL hf B).event S) =
      ∫⁻ z in (Search.high L B f)ᶜ ∩ Prod.fst ⁻¹' S, xp (H f z) ∂base d := by
  refine Attempt.thin_law (basic hL hf B) (base d) (H_m hL hf).exp (exp_pos _) ?_ hS
  intro z hz
  exact ⟨(exp_pos _).le, exp_le_exp.mpr (le_of_not_gt hz)⟩

end Low

end GaussianTilts.Latency
