module

public import GaussianTilts.Statements
public import GaussianTilts.ProgramCompile

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Paper
open Set

/-! Equivalence between the paper's finite transcripts and the working
encoding by a single seed and a zero-padded reply sequence. -/

variable {Q Y : Type} [MeasurableSpace Q] [MeasurableSpace Y]
  {d : ℕ} {f : E d → ℝ} {r : ℝ}

theorem work_eq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ)
    (hr : 0 < r) (hN : Measurable N) :
    work μ N r = eLpNorm (fun t => (N t : ℝ)) (ENNReal.ofReal r) μ := by
  have h : Measurable (fun t => (N t : ℝ)) := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hN
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top h.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  simp [work]

theorem work_one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ) :
    work μ N 1 = ∫⁻ t, (N t : ℝ≥0∞) ∂μ := by simp [work]

namespace Algorithm
variable {A : Algorithm Q Y} {g : Q → ℝ} {t : A.Ω} {y z : Y} {n m : ℕ}

/-- The finite transcript semantics determine both report and query count.
No choice of witnesses in Solves can change the run. -/
theorem EndsAt.unique (h : A.EndsAt g t y n) (k : A.EndsAt g t z m) : n = m ∧ y = z := by
  obtain ⟨x,hx,hy⟩ := h
  obtain ⟨u,hu,hz⟩ := k
  have he (i : ℕ) (hi : i < n) (hj : i < m) : x ⟨i,hi⟩ = u ⟨i,hj⟩ := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      apply Sum.inl.inj (β := Y)
      rw [← hx,← hu]
      apply congrArg (A.action i)
      apply congrArg (Prod.mk t)
      exact funext fun j => congrArg g (ih j.val j.isLt (j.isLt.trans hi) (j.isLt.trans hj))
  rcases lt_trichotomy n m with hn|hn|hm
  · have eq : (fun j : Fin n => g (u ⟨j.val,j.isLt.trans hn⟩)) = g ∘ x :=
      funext fun j => (congrArg g (he _ j.isLt (j.isLt.trans hn))).symm
    have bad := hu ⟨n,hn⟩
    change A.action n (t,(fun j : Fin n => g (u ⟨j.val,j.isLt.trans hn⟩))) = _ at bad
    rw [eq,hy] at bad
    contradiction
  · subst m
    have eq : x = u := funext fun i => he _ i.isLt i.isLt
    rw [eq,hz] at hy
    exact ⟨rfl,(Sum.inr.inj hy).symm⟩
  · have eq : (fun j : Fin m => g (x ⟨j.val,j.isLt.trans hm⟩)) = g ∘ u :=
      funext fun j => congrArg g (he _ (j.isLt.trans hm) j.isLt)
    have bad := hx ⟨m,hm⟩
    change A.action m (t,(fun j : Fin m => g (x ⟨j.val,j.isLt.trans hm⟩))) = _ at bad
    rw [eq,hz] at bad
    contradiction

end Algorithm

def pad (n : ℕ) (v : Fin n → ℝ) : Replies := fun i => if h : i < n then v ⟨i,h⟩ else 0

theorem pad_m (n : ℕ) : Measurable (pad n) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i < n
  · simp only [pad,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [pad,dite_eq_right h]
    exact measurable_const

/-- Convert an oracle routine to a decision tree. The program is called
only with the n replies in view. Its internal counter is discarded. -/
def readProgram (p : Program Q ℝ Y) : Algorithm Q Y where
  Ω := ℝ
  μ := seedLaw
  action n t := Sum.elim Sum.inl (fun v : ℕ × Y => Sum.inr v.2) (p.call t.1 n (pad n t.2))
  valid n := (measurable_inl.sumElim (measurable_inr.comp measurable_snd)).comp
    (p.measurable_call measurable_fst (measurable_const (a := n)) ((pad_m n).comp measurable_snd))

theorem readProgram_ends {p : Program Q ℝ Y} {g : Q → ℝ} {t : ℝ} {y : Y} {n : ℕ}
    (h : p.Runs g t y n) : (readProgram p).EndsAt g t y n := by
  obtain ⟨x,hx,hend⟩ := h
  have hp (i : ℕ) : Program.Agrees g x i (pad i (fun j => g (x j.val))) := by
    intro j hj
    exact dite_eq_left hj
  refine ⟨fun i => x i.val,fun i => ?_,?_⟩
  · exact congrArg (Sum.elim Sum.inl (fun v : ℕ × Y => Sum.inr v.2))
      (hx _ i.isLt _ (hp _))
  · exact congrArg (Sum.elim Sum.inl (fun v : ℕ × Y => Sum.inr v.2))
      (hend _ le_rfl _ (hp _))

theorem readPolicy {P : Policy d Y} {b : ℝ≥0∞} {good : Measure Y → Prop}
    (hr : 0 < r) (hf : Measurable f) (ht : ∀ᵐ t ∂seedLaw, P.Terminates f t)
    (hg : good (seedLaw.map (P.out f))) (hc : P.cost r f ≤ b) :
    (readProgram P.asProgram).Solves f r b good := by
  refine ⟨P.out f,P.count f,P.out_measurable hf,P.count_measurable hf,
    ht.mono (fun _ h => readProgram_ends (Policy.runs_asProgram h)),hg,?_⟩
  exact (work_eq seedLaw (P.count f) hr (P.count_measurable hf)).trans_le hc

end Paper
end GaussianTilts
