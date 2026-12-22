module

public import GaussianTilts.JointPilotSmall

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Paper Pilot
namespace Amplify

variable {d : ℕ} {C α : ℝ} {p : Randomized d Unit ℝ} {f : Space d → ℝ}

def repeated (p : Randomized d Unit ℝ) (α : ℝ) : Randomized d Unit ℝ :=
  (independent p (boostCount α)).map (fun z => median z.2)
    ((median_measurable _).comp measurable_snd)

theorem repeat_run (h : Run p f C (1/4)) (ha : 0 < α) (hu : α ≤ 1/4) :
    Run (repeated p α) f ((boostCount α:ℝ)*C) α := by
  obtain ⟨y,N,hy,hN,ht,hb,he⟩ := h
  let n := boostCount α
  let Y t i := y (deck n t i)
  let M t i := N (deck n t i)
  have hm : Measurable (fun t => ∑ i, M t i) :=
    Finset.measurable_sum _ (fun i _ => hN.comp (card_law i).measurable)
  have hy' : Measurable Y := Measurable.of_eval fun i => hy.comp (card_law i).measurable
  refine ⟨median ∘ Y,fun t => ∑ i, M t i,(median_measurable _).comp hy',hm,?_,?_,?_⟩
  · have hl : ∀ᵐ t ∂seedLaw, ∀ i : Fin n, p.Runs f ((),deck n t i) (Y t i) (M t i) :=
      ae_all_iff.mpr fun i => (card_law i).quasiMeasurePreserving.ae ht
    filter_upwards [hl] with t hh
    have hq : (independent p n).Runs f ((),t) (Y t) (∑ i, M t i) :=
      Program.runs_collectFin (w := M t) (fun i => hh i)
    exact hq.map ((median_measurable _).comp measurable_snd)
  · intro t
    rw [Nat.cast_sum]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb (deck n t i))).trans_eq
      (by simp [n])
  · have hm' : Measurable (fun u : Fin n → ℝ => median (fun i => y (u i))) :=
      (median_measurable n).comp (Measurable.of_eval fun i => hy.comp (measurable_pi_apply i))
    have hs := measurableSet_lt (measurable_const (a := (1:ℝ))) (hm'.sub_const (logZ f)).abs
    exact ((deck_law n).measureReal_preimage hs.nullMeasurableSet).trans_le
      (median_confidence hy he ha hu)

theorem repeats_bound {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) :
    (boostCount (ε/4) : ℝ) ≤ 128 * Real.log (2/ε) := by
  have h₂ : Real.log 2 ≤ Real.log (2/ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ he]; linarith)
  refine le_trans (boostCount_le (by positivity : 0 < ε/4) (by linarith)) ?_
  rw [show 1/(ε/4) = 2*(2/ε) by ring,Real.log_mul (by norm_num) (by positivity)]
  linarith

end Amplify

/-- The median of independent capped pilots has logarithmic overhead in
the inverse failure probability and a deterministic bound on the queries. -/
theorem amplified : ∃ A > (0:ℝ), ∀ L ε : ℝ, 1 ≤ L → 0 < ε → ε ≤ 1/2 →
    ∀ d : ℕ, 0 < d → ∃ p : Pilot.Randomized d Unit ℝ,
    ∀ f : Space d → ℝ, IsInput L f → ∃ (y : ℝ → ℝ) (N : ℝ → ℕ),
      Measurable y ∧ Measurable N ∧ (∀ᵐ t ∂seedLaw, p.Runs f ((),t) (y t) (N t)) ∧
      (∀ t, (N t:ℝ) ≤ A * scale (L^2) * Real.log (2/ε)) ∧
      seedLaw.real {t | 1 < |logZ f - y t|} ≤ ε/4 := by
  obtain ⟨D,hD,hp⟩ := Amplify.initial
  refine ⟨128*D,by positivity,?_⟩
  intro L ε hL he hu d _
  obtain ⟨p,h⟩ := hp L hL d
  refine ⟨Amplify.repeated p (ε/4),?_⟩
  intro f hf
  obtain ⟨y,N,hy,hN,ht,hb,ha⟩ := Amplify.repeat_run (h f hf) (by positivity : 0 < ε/4) (by linarith)
  refine ⟨y,N,hy,hN,ht,fun t => (hb t).trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (Amplify.repeats_bound he hu)
      (mul_pos hD (scale_pos (L^2))).le).trans_eq (by ring)
  · simpa only [abs_sub_comm (logZ f)] using ha

end GaussianTilts.Joint
