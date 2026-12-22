module

public import GaussianTilts.StepFullRecord

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Classical
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Step.Full

variable {d m : ℕ} {Ω β T : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure β} {ρ : Measure T}
  {D : Local.Source d β T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

/-! The actual reported state and score are projections of the augmented
record. All identities in this file are pathwise, including on failed or
inaccurate pilot tapes. -/

open Allocation (Result)

variable (p : Sensor d Ω)

def project (l : Space d → β → ℝ) (δ n : ℝ) : Unit ⊕ Record d Ω m β → Result (Space d) :=
  Sum.map id (fun z => (state z,score p l δ n z))

theorem project_meas (hl : Measurable (Function.uncurry l)) (δ n : ℝ) :
    Measurable (project (m := m) p l δ n) :=
  measurable_id.sumMap (state_meas.prodMk (score_meas p hl δ n))

omit [MeasurableSpace β] in
theorem value_pos (l : Space d → β → ℝ) (δ : ℝ) (z : Local.Full.Record d β) :
    0 < Local.Full.value l δ z := by
  rcases z with z|⟨i,j,x,a⟩
  · exact Local.broadScore_pos z
  · exact Local.score_pos (Local.coeff_pos i) _ _

omit [MeasurableSpace β] [MeasurableSpace Ω] in
theorem bonus_nonneg (l : Space d → β → ℝ) (δ : ℝ) (z : Record d Ω m β) :
    0 ≤ bonus l δ z := by
  rcases z with ⟨_,_|w⟩
  · exact le_rfl
  · exact (value_pos l δ w).le

omit [MeasurableSpace β] in
theorem score_pos (l : Space d → β → ℝ) (δ n : ℝ) (z : Record d Ω m β) :
    0 < score p l δ n z :=
  add_pos_of_pos_of_nonneg (p.R_pos _) (mul_nonneg (kappa_pos _).le (bonus_nonneg _ _ _))

theorem forward_bonus (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (z : Input d Ω m T) :
    bonus l δ (forward p D l δ z) =
      p.flag (z.1 none) * D.forwardScore l δ (z.1 none).1 z.2 := by
  by_cases h : z.1 none ∈ p.request
  · simp only [forward,ite_eq_left h,bonus,Sum.elim_inr,Local.Full.forward_value,
      Sensor.flag,Set.indicator_of_mem h,one_mul]
  · simp only [forward,ite_eq_right h,bonus,Sum.elim_inl,Sensor.flag,
      Set.indicator_of_notMem h,zero_mul]

theorem forward_score (D : Local.Source d β T) (l : Space d → β → ℝ) (δ n : ℝ)
    (z : Input d Ω m T) :
    score p l δ n (forward p D l δ z) = p.score n (D.forwardScore l δ) z.1 z.2 := by
  rw [score, forward_bonus, ← mul_assoc]
  rfl

theorem forward_projection (D : Local.Source d β T) (l : Space d → β → ℝ) (δ n : ℝ)
    (w : Space d) (t : Tape d Ω (Local.ForwardTape d T) m) :
    let z := forward p D l δ (join (w,t))
    (state z,score p l δ n z) = (w,p.forward n (D.forwardScore l δ) w t) :=
  Prod.ext rfl (forward_score p D l δ n _)

omit [MeasurableSpace Ω] in
theorem rare_state (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (t : Rare d Ω m T) :
    (rare D l δ t).1 = Sensor.completed (D.reversePair l δ t.1).1 t.2 := by
  simp only [rare,complete,Local.Full.reverse_pair]

theorem rare_score (D : Local.Source d β T) (l : Space d → β → ℝ) (δ n : ℝ)
    (t : Rare d Ω m T) :
    score p l δ n (rare D l δ t) =
      p.R (Sensor.completed (D.reversePair l δ t.1).1 t.2) + kappa n * D.reverseScore l δ t.1 := by
  simp only [score,rare,complete,Local.Full.reverse_pair,bonus,Sum.elim_inr,Local.Full.reverse_value]

theorem keep_iff (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (t : Rare d Ω m T) :
    t ∈ keep p D l δ ↔ t.1 ∈ D.reverseOK l δ ∧
      (Sensor.completed (D.reversePair l δ t.1).1 t.2) none ∈ p.request := by
  simp only [keep,trigger,Set.mem_ofPred_eq,rare_state]

/-- The full reverse result projects to the exact report in Step.Sensor,
including the local failure atom. -/
theorem reverse_projection (D : Local.Source d β T) (ν : Measure β) [SFinite ν]
    (hl : Measurable (Function.uncurry l)) (δ n : ℝ) (z : Back d Ω m T) :
    project p l δ n (result p D l δ z) = p.reverse n (D.ops ν δ hl) z := by
  rcases z with c|a
  · rw [result,ite_eq_left (show Sum.inl c ∈ good p D l δ from trivial)]
    change Sum.inr (state (central p D l δ c),score p l δ n (central p D l δ c)) =
      Sum.inr (((p.selected c.1) none).1, p.score n (D.forwardScore l δ) (p.selected c.1) c.2)
    rw [central,forward_score]
    rfl
  · change project p l δ n (result p D l δ (.inr a)) =
      if a.1 ∈ D.reverseOK l δ ∧ (Sensor.completed (D.reversePair l δ a.1).1 a.2) none ∈ p.request
      then .inr ((D.reversePair l δ a.1).1,
        p.R (Sensor.completed (D.reversePair l δ a.1).1 a.2)+kappa n*D.reverseScore l δ a.1)
      else .inl ()
    by_cases ha : a ∈ keep p D l δ
    · rw [result,ite_eq_left (show Sum.inr a ∈ good p D l δ from ha),ite_eq_left ((keep_iff p D l δ a).mp ha)]
      change Sum.inr (state (rare D l δ a),score p l δ n (rare D l δ a)) = _
      rw [rare_score,state,rare_state]
      rfl
    · rw [result,ite_eq_right (show Sum.inr a ∉ good p D l δ from ha),ite_eq_right (mt (keep_iff p D l δ a).mpr ha)]
      rfl

end GaussianTilts.Step.Full
