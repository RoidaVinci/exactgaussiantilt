module

public import GaussianTilts.MissJointParity
public import GaussianTilts.Additional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

/-! The hard family is sampled by ordinary deterministic decision trees on each
fixed tape. A missing bit can be flipped without changing the trace of probes. -/

variable {d k m n : ℕ} {L h R : ℝ} {g : Family k m} {t : ℝ}

theorem policy_done {A : Algorithm (E d) (E d)} (hn : A.Capped n)
    (f : Space d → ℝ) (t : ℝ) : A.policy.done f t n := by
  unfold Policy.done
  change A.observe n (A.policy.state f t n) ∈ Set.range Sum.inr
  unfold Algorithm.observe
  obtain ⟨y,hy⟩ := hn (Program.decode A.μ (A.policy.state f t n).1)
    (fun j => (A.policy.state f t n).2 j.val)
  exact ⟨y,hy.symm⟩

variable {P : Sampler (k*m+1)} {S T : Finset (Fin k)}

def seen (P : Sampler (k*m+1)) (n : ℕ) (L h R : ℝ) (t : ℝ) (g : Family k m)
    (S : Finset (Fin k)) (i : Fin k) :=
  ∃ j < n, g i ∈ hitsAt h R i (P.probe (hard L h R S g) t j)

def change (i : Fin k) (S : Finset (Fin k)) :=
  if i ∈ S then S.erase i else insert i S

theorem change_twice (S : Finset (Fin k)) (i : Fin k) : change i (change i S) = S := by
  by_cases hi : i ∈ S
  · simp [change,hi,Finset.insert_erase hi]
  · simp [change,hi]

theorem change_elsewhere {j i : Fin k} (hji : j ≠ i) : j ∈ S ↔ j ∈ change i S := by
  by_cases hi : i ∈ S <;> simp [change,hi,hji]

theorem change_sign (i : Fin k) (S : Finset (Fin k)) :
    (-1:ℝ)^(change i S).card = -((-1:ℝ)^S.card) := by
  by_cases hi : i ∈ S
  · have he : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
    rw [change,ite_eq_left hi,← he,pow_succ]; ring
  · rw [change,ite_eq_right hi,Finset.card_insert_of_notMem hi,pow_succ]; ring

theorem ignore_bit {i : Fin k} (hmiss : ¬ seen P n L h R t g S i) :
    ∀ j < n, hard L h R S g (P.probe (hard L h R S g) t j) =
      hard L h R (change i S) g (P.probe (hard L h R S g) t j) :=
  fun j hj => hard_agrees L fun u hu => change_elsewhere
    (show u ≠ i from fun he => hmiss ⟨j,hj,he ▸ hu⟩)

theorem unchanged_seen {i : Fin k} (hmiss : ¬ seen P n L h R t g S i) :
    seen P n L h R t g (change i S) = seen P n L h R t g S := by
  have hp (j : ℕ) (hj : j < n) :
      P.probe (hard L h R S g) t j = P.probe (hard L h R (change i S) g) t j := by
    rw [Policy.probe,Policy.probe,Policy.state,Policy.state,
      P.history_agrees (n := j) (fun u hu => ignore_bit hmiss u (hu.trans hj))]
  funext u
  apply propext
  constructor
  · rintro ⟨j,hj,hh⟩
    exact ⟨j,hj,by rw [hp j hj]; exact hh⟩
  · rintro ⟨j,hj,hh⟩
    exact ⟨j,hj,by rw [← hp j hj]; exact hh⟩

theorem unchanged_out (hn : ∀ f t, P.done f t n) {i : Fin k}
    (hmiss : ¬ seen P n L h R t g S i) :
    P.out (hard L h R (change i S) g) t = P.out (hard L h R S g) t := by
  have h := hn (hard L h R S g) t
  exact (P.indistinguishable ⟨n,h⟩
    (fun j hj => ignore_bit hmiss j (hj.trans_le (P.count_le _ _ h)))).2.2

theorem alt_cancel (hk : 1 ≤ k) (hn : ∀ f t, P.done f t n)
    (hu : ∀ S, ∃ i, ¬ seen P n L h R t g S i) (u : Space (k*m+1) → ℝ) :
    alt (fun S => u (P.out (hard L h R S g) t)) = 0 := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let pick := fun H : Fin k → Prop => Classical.epsilon (fun i => ¬ H i)
  let p S := pick (seen P n L h R t g S)
  have hp (S : Finset (Fin k)) : ¬ seen P n L h R t g S (p S) :=
    Classical.epsilon_spec (hu S)
  let flip := fun S => change (p S) S
  have hi : Function.Involutive flip := by
    intro S
    have he : p (flip S) = p S := congrArg pick (unchanged_seen (hp S))
    exact (congrArg (fun i => change i (flip S)) he).trans (change_twice S (p S))
  let v (S : Finset (Fin k)) := (-1:ℝ)^S.card * u (P.out (hard L h R S g) t)
  have hv (S : Finset (Fin k)) : v (flip S) = -v S := by
    unfold v flip
    rw [change_sign,unchanged_out hn (hp S),neg_mul]
  let e : Finset (Fin k) ≃ Finset (Fin k) := ⟨flip,flip,hi,hi⟩
  have hs : (∑ S, v (flip S)) = ∑ S, v S := Equiv.sum_comp e v
  simp_rw [hv,Finset.sum_neg_distrib] at hs
  change (∑ S, v S) = 0
  linarith

end GaussianTilts.Miss.Joint
