module

public import GaussianTilts.MissJointCover
public import GaussianTilts.MissJointRefresh

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

variable {k m n : ℕ} {L h R t q : ℝ} {g : Family k m}
variable {P : Sampler (k*m+1)} {S I : Finset (Fin k)} {τ : Fin k → Fin n}

abbrev directions (k m : ℕ) : Measure (Family k m) := Measure.pi (fun _ => gaussian m)

theorem refresh_bound (i : Fin k) {A B : Set (Family k m)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hb : ∀ g, (gaussian m).real {x | Function.update g i x ∈ A} ≤
      B.indicator (fun _ => q) g) :
    (directions k m).real A ≤ (directions k m).real B * q := by
  have h := refresh_preserving i (gaussian m)
  rw [← h.measureReal_preimage hA.nullMeasurableSet,sections _ _ (hA.preimage h.measurable)]
  have hh := integral_mono_of_nonneg (μ := directions k m)
    (Eventually.of_forall (fun _ => measureReal_nonneg))
    ((integrable_const q).indicator hB) (Eventually.of_forall hb)
  rw [integral_indicator_const _ hB,smul_eq_mul] at hh
  exact hh

def assigned (P : Sampler (k*m+1)) (L h R : ℝ) (S : Finset (Fin k)) (τ : Fin k → Fin n)
    (t : ℝ) (I : Finset (Fin k)) :=
  {g : Family k m | ∀ i ∈ I, reveal P L h R S τ i t g}

theorem section_measurable {X : Type} [MeasurableSpace X] (F : ℝ → X → Prop)
    (hf : MeasurableSet {p : ℝ × X | F p.1 p.2}) (t : ℝ) :
    MeasurableSet {x | F t x} :=
  hf.preimage (measurable_const (a := t) |>.prodMk measurable_id)

theorem assigned_measurable (P : Sampler (k*m+1)) (L h R : ℝ) (S : Finset (Fin k))
    (τ : Fin k → Fin n) (t : ℝ) (I : Finset (Fin k)) :
    MeasurableSet (assigned P L h R S τ t I) := by
  simp only [assigned,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    section_measurable (reveal P L h R S τ i) (measurable_reveal P L h R S τ i) t

theorem probe_update (P : Sampler (k*m+1)) (L h R : ℝ) (S : Finset (Fin k))
    {i j : Fin k} (hj : τ j ≤ τ i) (t : ℝ) (g : Family k m) (x : Space m) :
    probeAt P L h R S τ j t (Function.update g i x) = probeAt P L h R S τ j t g := by
  have he : hard L h R (early S τ j) (Function.update g i x) = hard L h R (early S τ j) g :=
    hard_depends _ _ _ fun u hu => Function.update_of_ne
      (show u ≠ i from fun e => by
        subst u
        exact (not_lt_of_ge hj) (Finset.mem_filter.mp hu).2) _ _
  rw [probeAt,probeAt,he]

theorem assigned_subset {i : Fin k} (hi : i ∈ I) (hmax : ∀ j ∈ I, τ j ≤ τ i)
    {x : Space m} (hx : Function.update g i x ∈ assigned P L h R S τ t I) :
    x ∈ hitsAt h R i (probeAt P L h R S τ i t g) ∧
      g ∈ assigned P L h R S τ t (I.erase i) := by
  constructor
  · have hh := hx i hi
    rw [reveal,Function.update_self,probe_update _ _ _ _ _ le_rfl] at hh
    exact hh
  · intro j hj
    obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
    have hh := hx j hj
    rw [reveal,Function.update_of_ne hn,probe_update _ _ _ _ _ (hmax j hj)] at hh
    exact hh

theorem assignment_bound (P : Sampler (k*m+1)) (L : ℝ) (hq : 0 ≤ q)
    (hu : ∀ (i : Fin k) (z : Space (k*m+1)), (gaussian m).real (hitsAt h R i z) ≤ q)
    (S : Finset (Fin k)) (τ : Fin k → Fin n) (t : ℝ) (I : Finset (Fin k)) :
    (directions k m).real (assigned P L h R S τ t I) ≤ q^I.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hn
    · simp [assigned]
    obtain ⟨i,hi,hm⟩ := I.exists_max_image τ hn
    have hh := ih (I.erase i) (Finset.erase_ssubset hi)
    rw [← Finset.card_erase_add_one hi,pow_succ]
    refine le_trans (refresh_bound i (assigned_measurable _ _ _ _ _ _ _ _)
      (assigned_measurable _ _ _ _ _ _ _ _) ?_) (mul_le_mul_of_nonneg_right hh hq)
    intro g
    by_cases hg : g ∈ assigned P L h R S τ t (I.erase i)
    · rw [indicator_of_mem hg]
      exact le_trans (measureReal_mono fun _ hx => (assigned_subset hi hm hx).1) (hu i _)
    · rw [indicator_of_notMem hg]
      have he : {x | Function.update g i x ∈ assigned P L h R S τ t I} = ∅ :=
        eq_empty_of_forall_notMem fun _ hx => hg (assigned_subset hi hm hx).2
      rw [he,measureReal_empty]

end GaussianTilts.Miss.Joint
