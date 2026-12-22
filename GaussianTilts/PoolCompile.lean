module

public import GaussianTilts.PoolRestart
public import GaussianTilts.ProgramTranslate
public import GaussianTilts.PaperTranscript

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Compile

variable {d : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {P : Program (Query d) X (E d)} {f : E d → ℝ}
    {n : ℕ} {x : X} {y : E d} {c : X → ℕ} {g : X → E d} {b B : ℝ}

def scalar (P : Program (Query d) X (E d)) : Program (E d) X (E d) :=
  P.translate (fun t => point t.2) Prod.snd (point_measurable.comp measurable_snd)
    measurable_snd

omit [StandardBorelSpace X] in
theorem scalar_runs (h : P.Runs (f ∘ point) x y n) :
    (scalar P).Runs f x y n :=
  h.translate _ _ (fun _ => rfl)

theorem scalar_ends {A : Algorithm (Query d) (E d)} {t : A.Ω}
    (h : A.EndsAt (f ∘ point) t y n) : (scalarAlgorithm A).EndsAt f t y n := by
  obtain ⟨q,hq,he⟩ := h
  refine ⟨point ∘ q,fun i => ?_,?_⟩
  · exact congrArg (Sum.map point id) (hq i)
  · exact congrArg (Sum.map point id) he

def tree (P : Program (Query d) X (E d)) (μ : Measure X) [IsProbabilityMeasure μ] :=
  readProgram (P.pre _ (Program.decode_measurable μ))

theorem transcripts (hr : ∀ᵐ x ∂μ, P.RunsLE (f ∘ point) x (g x) (c x)) :
    ∀ᵐ t ∂seedLaw, (tree P μ).EndsAt (f ∘ point) t (g (Program.decode μ t))
      (((scalar P).compile μ).count f t) ∧
      ((scalar P).compile μ).count f t ≤ c (Program.decode μ t) := by
  filter_upwards [(Program.decode_law μ).quasiMeasurePreserving.ae hr] with t ht
  obtain ⟨n,hn,hrun⟩ := ht
  have he := (scalar_runs hrun).compile.2.2
  rw [he]
  exact ⟨readProgram_ends (p:=P.pre _ (Program.decode_measurable μ)) hrun,hn⟩

theorem expense_bound (hr : ∀ᵐ x ∂μ, P.RunsLE (f ∘ point) x (g x) (c x))
    (hc : Measurable c) (k : ℕ) :
    Plan.expense seedLaw (((scalar P).compile μ).count f) k ≤ Plan.expense μ c k := by
  rw [Plan.expense,Plan.expense,← (Program.decode_law μ).lintegral_comp (Plan.expense_m hc k)]
  refine lintegral_mono_ae ?_
  filter_upwards [transcripts hr] with t ht
  exact pow_le_pow_left₀ bot_le (Nat.cast_le.mpr ht.2) k

theorem paid (hr : ∀ᵐ x ∂μ, P.RunsLE (f ∘ point) x (g x) (c x))
    (hg : Measurable g) (hc : Measurable c) (hf : IsInput 1 f)
    (hl : μ.map g = target f)
    (h₁ : Plan.expense μ c 1 ≤ ENNReal.ofReal b) (h₂ : Plan.expense μ c 2 ≤ ENNReal.ofReal B) :
    Paid (tree P μ) f b B := by
  refine ⟨g ∘ Program.decode μ,((scalar P).compile μ).count f,
    hg.comp (Program.decode_measurable μ),((scalar P).compile μ).count_measurable hf.measurable,
    ?_,?_,?_,(expense_bound hr hc 2).trans h₂⟩
  · exact (transcripts hr).mono fun _ ht => ⟨ht.1,scalar_ends ht.1⟩
  · change Exact f (seedLaw.map (g ∘ Program.decode μ))
    rw [← Measure.map_map hg (Program.decode_measurable μ),(Program.decode_law μ).map_eq,hl]
    exact fun s _ => tilted_real_apply hf.integrable_exp s
  · have he := (expense_bound hr hc 1).trans h₁
    rw [Plan.expense_one] at he
    exact he

end Compile

end GaussianTilts.Paper.Balanced.Wrapper
