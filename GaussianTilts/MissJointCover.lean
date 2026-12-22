module

public import GaussianTilts.MissJointTrace

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

/-! Guess the first reveal time of every hidden coordinate. The probe at time
τᵢ can be computed with only the coordinates revealed strictly before τᵢ.
No conditional independence of transcripts is needed. -/

variable {k m n : ℕ} {L h R : ℝ} {g : Family k m} {t : ℝ}
variable {P : Sampler (k*m+1)} {S : Finset (Fin k)}

def early (S : Finset (Fin k)) (τ : Fin k → Fin n) (i : Fin k) :=
  S.filter (fun j => τ j < τ i)

def probeAt (P : Sampler (k*m+1)) (L h R : ℝ) (S : Finset (Fin k)) (τ : Fin k → Fin n)
    (i : Fin k) (t : ℝ) (g : Family k m) :=
  P.probe (hard L h R (early S τ i) g) t (τ i)

def reveal (P : Sampler (k*m+1)) (L h R : ℝ) (S : Finset (Fin k)) (τ : Fin k → Fin n)
    (i : Fin k) (t : ℝ) (g : Family k m) :=
  g i ∈ hitsAt h R i (probeAt P L h R S τ i t g)

def cover (P : Sampler (k*m+1)) (n : ℕ) (L h R : ℝ) : Set (ℝ × Family k m) :=
  {p | ∃ (S : Finset (Fin k)) (τ : Fin k → Fin n), ∀ i, reveal P L h R S τ i p.1 p.2}

theorem measurable_hist {X : Type} [MeasurableSpace X] {d : ℕ} (P : Sampler d)
    (F : X → Space d → ℝ) (hf : Measurable (fun p : X × Space d => F p.1 p.2)) (n : ℕ) :
    Measurable (fun p : ℝ × X => P.hist (F p.2) p.1 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun i => ?_
    simp only [Policy.hist,Function.update_apply]
    by_cases hi : i = n
    · simp only [ite_eq_left hi]
      have hs := (P.measurable_point n).comp (measurable_fst.prodMk ih)
      exact hf.comp (measurable_snd.prodMk hs)
    · simp only [ite_eq_right hi]
      exact ih.eval

theorem measurable_trace {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {d : ℕ} (P : Sampler d) (u : X → Y) (hu : Measurable u)
    (F : X → Space d → ℝ) (hf : Measurable (fun p : X × Space d => F p.1 p.2))
    (H : Space d → Set Y) (hh : MeasurableSet {p : Y × Space d | p.1 ∈ H p.2}) (n : ℕ) :
    MeasurableSet {p : ℝ × X | u p.2 ∈ H (P.probe (F p.2) p.1 n)} := by
  have hs := (P.measurable_point n).comp (measurable_fst.prodMk (measurable_hist P F hf n))
  exact hh.preimage ((hu.comp measurable_snd).prodMk hs)

theorem measurable_reveal (P : Sampler (k*m+1)) (L h R : ℝ) (S : Finset (Fin k))
    (τ : Fin k → Fin n) (i : Fin k) :
    MeasurableSet {p : ℝ × Family k m | reveal P L h R S τ i p.1 p.2} := by
  unfold reveal probeAt
  exact measurable_trace (X := Family k m) (Y := Space m) P
    (fun g => g i) (measurable_pi_apply i)
    (hard L h R (early S τ i)) (hard_measurable _ _ _ _) (hitsAt h R i)
    (hitsAt_measurable h R i) (τ i)

theorem measurable_cover (P : Sampler (k*m+1)) (n : ℕ) (L h R : ℝ) :
    MeasurableSet (cover P n L h R) := by
  simp only [cover,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun τ =>
    MeasurableSet.iInter (measurable_reveal P L h R S τ)

theorem cover_of_seen (hs : ∀ i, seen P n L h R t g S i) :
    (t,g) ∈ cover P n L h R := by
  classical
  let τ := fun i => (⟨Nat.find (hs i),(Nat.find_spec (hs i)).1⟩ : Fin n)
  have first (i : Fin k) (j : ℕ) (hj : j < n)
      (hh : g i ∈ hitsAt h R i (P.probe (hard L h R S g) t j)) :
      (τ i).val ≤ j := Nat.find_min' (hs i) ⟨hj,hh⟩
  refine ⟨S,τ,fun i => ?_⟩
  have he (j : ℕ) (hj : j < (τ i).val) :
      hard L h R S g (P.probe (hard L h R S g) t j) =
        hard L h R (early S τ i) g (P.probe (hard L h R S g) t j) := by
    refine hard_agrees L fun u hu => ?_
    have hτ : τ u < τ i := Nat.lt_of_le_of_lt (first u j (hj.trans (τ i).isLt) hu) hj
    simp [early,hτ]
  have hp : P.probe (hard L h R S g) t (τ i) = probeAt P L h R S τ i t g := by
    unfold probeAt Policy.probe Policy.state
    rw [P.history_agrees he]
  unfold reveal
  rw [← hp]
  exact (Nat.find_spec (hs i)).2

theorem cancel_off_cover (hk : 1 ≤ k) (hn : ∀ f t, P.done f t n)
    (hu : (t,g) ∉ cover P n L h R) (u : Space (k*m+1) → ℝ) :
    alt (fun S => u (P.out (hard L h R S g) t)) = 0 := by
  refine alt_cancel hk hn ?_ u
  intro S
  exact not_forall.mp (fun hs => hu (cover_of_seen (S := S) hs))

end GaussianTilts.Miss.Joint
