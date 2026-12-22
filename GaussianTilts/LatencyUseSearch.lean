module

public import GaussianTilts.LatencyPairMoment
public import GaussianTilts.LatencyRestoreLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

open Paper (E Search Lip Routine Corrector Correction)
open Paper.Search (H base seed budget)
variable {d K : ℕ} {f : E d → ℝ} {a c L B : ℝ} {S : Search d} {z : Site d}

theorem budget_m (hL : 0 ≤ L) (hf : Lip L f) (K : ℕ) :
    Measurable (Function.uncurry (budget K f)) := by
  have h := H_m hL hf
  unfold Function.uncurry budget
  exact measurable_const.mul (((h.comp measurable_fst).nat_ceil.add measurable_snd).add
    measurable_const)

def inquiry (S : Search d) (j : ℕ) : Job (E d) (Site d) := (S.test j).toProgram

def plan (hL : 0 ≤ L) (hf : Lip L f) (D : S.Law f L B a c K) : Plan (Site d) :=
  ⟨Function.uncurry D.Y,budget K f,D.hmY,budget_m hL hf _⟩

def checks (hL : 0 ≤ L) (hf : Lip L f) (D : S.Law f L B a c K) (j : ℕ) : Toss (Site d) where
  bit p := decide (D.Y p.1 p.2 = (j,false))
  cost p := budget K f p.1 j
  mb := (measurable_of_countable (fun y : Report => decide (y = (j,false)))).comp D.hmY
  mc := (budget_m hL hf _).comp (measurable_fst.prodMk measurable_const)

theorem inquiry_runs (hL : 0 ≤ L) (hf : Lip L f) (D : S.Law f L B a c K)
    (hz : z ∈ Search.high L B f) (j : ℕ) :
    Runs (inquiry S j) f z (checks hL hf D j) :=
  Eventually.of_forall fun t => Routine.toProgram_runsLE (D.test z hz t j)

theorem profile (hL : 0 ≤ L) (hf : Lip L f) (D : S.Law f L B a c K)
    (hk : 0 < K) (ha : 0 < a) (hB : threshold a ≤ B) (hz : z ∈ Search.high L B f) :
    Profile (checks hL hf D) z (stamina K a L) (gain a L (H f z)) ((plan hL hf D).freq z) where
  large := gain_large ha hB hz
  nonneg _ := measureReal_nonneg
  bound j := D.failure z hz j
  wins j := by
    unfold Toss.win Plan.freq
    apply congrArg seedLaw.real
    ext t
    simp [checks,plan]
  budget j _ := burst hk ha hB hz j

def drive (S : Search d) : Job (E d) (Site d) :=
  restore S.full.toProgram (payment (inquiry S))

def adjust (hL : 0 ≤ L) (hf : Lip L f) (D : S.Law f L B a c K) : Toss (Site d) :=
  (plan hL hf D).restore (bonus (checks hL hf D))

theorem drive_runs (hL : 0 ≤ L) (hf : Lip L f) (D : S.Law f L B a c K)
    (hk : 0 < K) (ha : 0 < a) (hB : threshold a ≤ B) (hz : z ∈ Search.high L B f) :
    Runs (drive S) f z (adjust hL hf D) := by
  refine restore_runs ?_ ((profile hL hf D hk ha hB hz).bonus_runs
    (inquiry_runs hL hf D hz))
  exact Eventually.of_forall fun t => Routine.toProgram_runsLE (D.full z hz t)

def corrector (S : Search d) : Corrector d :=
  Routine.ofProgram ((drive S).post reward (measurable_of_countable _))

theorem complete (hL : 0 ≤ L) (hf : Lip L f) (D : S.Law f L B a c K)
    (hk : 0 < K) (ha : 0 < a) (hB : threshold a ≤ B) :
    Nonempty (Correction (corrector S) D (pace K a) 40) := by
  let R := adjust hL hf D
  refine ⟨{
    value := fun p => reward (R.bit p)
    work := R.cost
    mv := (measurable_of_countable reward).comp R.mb
    mw := R.mc
    range := fun _ _ => reward_range _
    runs := ?_
    unbiased := ?_
    cost := ?_ }⟩
  · intro x hx
    filter_upwards [drive_runs hL hf D hk ha hB hx] with u hu
    exact Routine.ofProgram_runsLE (hu.post (measurable_of_countable reward))
  · intro x hx
    have h := profile hL hf D hk ha hB hx
    rw [D.mass]
    refine ⟨?_,h.restoration⟩
    exact sub_pos.mpr (lt_of_le_of_lt h.toRare.sum_le (by norm_num))
  · refine weighted_moment hk ha hB hL hf D R.cost ?_
    intro x hx
    have h := (profile hL hf D hk ha hB hx).restoration_M (fun j => burst hk ha hB hx j)
    unfold Toss.M at h
    simp only [price_zero] at h
    exact h

end GaussianTilts.Latency.Bounded
