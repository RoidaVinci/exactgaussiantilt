module

public import GaussianTilts.JointConfidence
public import GaussianTilts.PaperMinimax
public import GaussianTilts.CappedProof

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

open Paper
variable {d : ℕ} {f : Space d → ℝ} {p : Randomized d Unit ℝ} {A ε l L : ℝ}

theorem tv_centered {y : ℝ → Space d} (hy : Measurable y)
    (hf : IsObserved (L^2) 0 f)
    (h : ∀ v, BM v → (∀ x, |v x| ≤ 1) → (∫ x, v x ∂target f) = 0 →
      |∫ t, v (y t) ∂seedLaw| ≤ A) :
    TV f A (seedLaw.map y) := by
  have := hf.probability
  intro s hs
  let m := (target f).real s
  let v := fun x => s.indicator (1 : Space d → ℝ) x - m
  have hb (x) : |v x| ≤ 1 := by
    have h₀ : 0 ≤ m := measureReal_nonneg
    have h₁ : m ≤ 1 := measureReal_le_one
    by_cases hx : x ∈ s
    · rw [show v x = 1-m by simp [v,hx],abs_le]; constructor <;> linarith
    · rw [show v x = 0-m by simp [v,hx],abs_le]; constructor <;> linarith
  have hv : BM v := ⟨(measurable_const.indicator hs).sub measurable_const,1,hb⟩
  have hi (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
      (∫ x, v x ∂μ) = μ.real s - m := by
    unfold v
    have ht : Integrable (s.indicator (1 : Space d → ℝ)) μ :=
      (integrable_const _).indicator hs
    rw [integral_sub ht (integrable_const _),
      integral_indicator_one hs,integral_const,probReal_univ,one_smul]
  have h₀ := h v hv hb ((hi (target f)).trans (sub_self m))
  have : IsProbabilityMeasure (seedLaw.map y) := ⟨by rw [Measure.map_apply hy MeasurableSet.univ, preimage_univ,measure_univ]⟩
  rw [← integral_map hy.aemeasurable hv.meas.aestronglyMeasurable,hi] at h₀
  rw [← target_exact hf s hs]
  exact h₀

def decision (p : Randomized d Unit (Space d)) : Algorithm (E d) (E d) :=
  readProgram (p.pre (fun t => ((),t)) (measurable_const.prodMk measurable_id))

theorem cut_decision {q : Randomized d Unit (Space d)} {C : ℝ} {n : ℕ}
    (V : Execution q f 1 C) (ht : TV f (3*ε/4) (seedLaw.map (V.value ())))
    (hp : seedLaw.real {t | n < V.charge () t} ≤ ε/4) :
    ((decision q).cut n 0).Solves f 1 ⊤ (TV f ε) := by
  let y := V.value ()
  let N := V.charge ()
  have hy := V.value_m ()
  have hN := V.charge_m ()
  have he : ∀ᵐ t ∂seedLaw, (decision q).EndsAt f t (y t) (N t) :=
    (V.ae_runs ()).mono fun t h => readProgram_ends
      (Program.Runs.pre (w := t) (measurable_const.prodMk measurable_id) h)
  refine ⟨fun t => if N t ≤ n then y t else 0, fun t => min (N t) n,
    Measurable.ite (measurableSet_le hN measurable_const) hy measurable_const,
    hN.min measurable_const,he.mono fun _ h => h.cut n 0,?_,le_top⟩
  intro s hs
  have hu := ((decision q).cut_law n 0 y N hy hN s hs).trans hp
  exact (abs_sub_le _ _ _).trans ((add_le_add hu (ht s hs)).trans (by linarith))

namespace Source

theorem solves (S : Source d l) (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f)
    {U : Execution p f 1 A} (hl : 0 ≤ l) (hm : Moment U l (l*A))
    (hu : seedLaw.real {t | 1 < |logZ f - U.value () t|} ≤ ε/4)
    (he : 0 < ε) (hε : ε ≤ 1/2) (n : ℕ)
    (hn : l*A + (rounds ε:ℝ)*((length L:ℝ)+l) - l*n ≤ -2*z ε) :
    ((decision (S.algorithm p L ε)).cut n 0).Solves f 1 ⊤ (TV f ε) := by
  refine cut_decision (S.run hL hf U ε)
    (tv_centered ((S.run hL hf U ε).value_m ()) hf
      (fun _ hv hb hc => S.run_error hL hf hu he hε hv hb hc)) ?_
  refine ((S.run_moment hL hf hm ε).tail hl () n).trans ((exp_le_exp.mpr hn).trans ?_)
  linarith [exp_bound he hε,exp_pos (-2*z ε)]

end Source

end GaussianTilts.Joint
