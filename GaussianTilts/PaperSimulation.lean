module

public import GaussianTilts.PaperTranscript

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Paper
open Set

namespace Algorithm
open Program (decode decode_law decode_measurable)
variable {Y : Type} [MeasurableSpace Y] {d : ℕ}
  (A : Algorithm (E d) Y) {f : E d → ℝ}

def observe (n : ℕ) (s : State) : E d ⊕ Y :=
  A.action n (decode A.μ s.1, fun j => s.2 j.val)

theorem observe_m (n : ℕ) : Measurable (A.observe n) :=
  (A.valid n).comp (((decode_measurable A.μ).comp measurable_fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd))

variable [Nonempty Y]

/-- Simulation of any finite-history algorithm with a standard Borel seed. -/
def policy : Policy d Y where
  point n s := Sum.elim id (fun _ => 0) (A.observe n s)
  report n s := Sum.elim (fun _ => Classical.choice ‹Nonempty Y›) id (A.observe n s)
  stop n s := A.observe n s ∈ Set.range Sum.inr
  measurable_point n := (measurable_id.sumElim measurable_const).comp (A.observe_m n)
  measurable_report n := ((measurable_const (a := Classical.choice ‹Nonempty Y›)).sumElim measurable_id).comp (A.observe_m n)
  measurable_stop n := measurableSet_range_inr.preimage (A.observe_m n)

variable {A} {t : ℝ} {y : Y} {n : ℕ}

theorem prefixActions (x : Fin n → E d)
    (hx : ∀ i : Fin n, A.action i.val
      (decode A.μ t,fun j => f (x ⟨j.val,j.isLt.trans i.isLt⟩)) = .inl (x i)) (i : Fin n) :
    A.observe i.val (A.policy.state f t i.val) = .inl (x i) := by
  suffices ∀ k (hk : k < n), A.observe k (A.policy.state f t k) = .inl (x ⟨k,hk⟩) from
    this i i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    unfold observe
    rw [← hx ⟨k,hk⟩]
    apply congrArg (A.action k)
    apply congrArg (Prod.mk (decode A.μ t))
    funext j
    change A.policy.hist f t k j.val = _
    rw [Policy.hist_eq,ite_eq_left j.isLt]
    exact congrArg f (congrArg (Sum.elim id (fun _ : Y => (0 : E d)))
      (ih j.val j.isLt (j.isLt.trans hk)))

theorem EndsAt.policy (h : A.EndsAt f (decode A.μ t) y n) :
    A.policy.Terminates f t ∧ A.policy.out f t = y ∧ A.policy.count f t = n := by
  obtain ⟨x,hx,ho⟩ := h
  have he : A.observe n (A.policy.state f t n) = .inr y := by
    unfold observe
    rw [← ho]
    apply congrArg (A.action n)
    apply congrArg (Prod.mk (decode A.μ t))
    funext j
    change A.policy.hist f t n j.val = _
    rw [Policy.hist_eq,ite_eq_left j.isLt]
    exact congrArg f (congrArg (Sum.elim id (fun _ : Y => (0 : E d))) (prefixActions x hx j))
  have hd : A.policy.done f t n := ⟨y,he.symm⟩
  have ht : A.policy.Terminates f t := ⟨_,hd⟩
  have hc : A.policy.count f t = n := by
    refine le_antisymm (A.policy.count_le f t hd) (le_of_not_gt fun hlt => ?_)
    obtain ⟨z,hz⟩ := A.policy.done_count f t ht
    have hbad := hz.trans (prefixActions x hx ⟨_,hlt⟩)
    contradiction
  refine ⟨ht,?_,hc⟩
  rw [Policy.out,hc]
  exact congrArg (Sum.elim (fun _ => Classical.choice ‹Nonempty Y›) id) he

theorem Solves.simulate {r : ℝ} {b : ℝ≥0∞} {good : Measure Y → Prop}
    (h : A.Solves f r b good) (hr : 0 < r) :
    (∀ᵐ t ∂seedLaw, A.policy.Terminates f t) ∧ good (seedLaw.map (A.policy.out f)) ∧
      A.policy.cost r f ≤ b := by
  obtain ⟨g,N,hg,hN,hend,hgood,hcost⟩ := h
  have hm := decode_law A.μ
  have hs := (hm.quasiMeasurePreserving.ae hend).mono fun t ht => ht.policy
  refine ⟨hs.mono (fun _ h => h.1),?_,?_⟩
  · have he : A.policy.out f =ᵐ[seedLaw] g ∘ decode A.μ := hs.mono fun _ h => h.2.1
    rw [Measure.map_congr he,← Measure.map_map hg hm.measurable,hm.map_eq]
    exact hgood
  · have he : (fun t => (A.policy.count f t : ℝ)) =ᵐ[seedLaw]
        (fun u => (N u : ℝ)) ∘ decode A.μ := hs.mono fun _ h => congrArg Nat.cast h.2.2
    have hmn : Measurable (fun u => (N u : ℝ)) := (measurable_of_countable (fun i : ℕ => (i:ℝ))).comp hN
    rw [Policy.cost,eLpNorm_congr_ae he,← eLpNorm_map_measure hmn.aestronglyMeasurable
      hm.measurable.aemeasurable,hm.map_eq,← work_eq _ _ hr hN]
    exact hcost

end Algorithm
end Paper
end GaussianTilts
