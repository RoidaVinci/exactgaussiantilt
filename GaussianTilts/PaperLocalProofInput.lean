module

public import GaussianTilts.PaperLocalProofRegular

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal GaussianTilts.Program
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Paper
namespace LocalVerification

variable {d : ℕ} {Q β T : Type} [MeasurableSpace Q] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure T} {ν : Measure β} {δ ξ r D : ℝ} {l : E d × β → ℝ}

/-! The parameter supplied to both routines is the center. The latent
routine is checked on its finite transcript before it is used at a
randomly chosen center. -/

abbrev lift {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Routine Q X Y) : Program Q (Unit × X) Y :=
  p.toProgram.pre Prod.snd measurable_snd

abbrev field (l : E d × β → ℝ) (_ : Unit) (x : E d) (v : β) := l (x,v)

variable [Nonempty Q] [StandardBorelSpace β] [StandardBorelSpace T]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {eval : Routine Q (E d × β) ℝ} {draw : Routine Q (E d × T) β} {f : Q → ℝ}

omit [StandardBorelSpace T] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem request (hδ : 0 < δ) (h₁ : δ ≤ 1) (hf : Measurable f) (hl : Measurable l)
    (hξ : 0 ≤ ξ) (ht : ξ ≤ Local.cStar / 2 * δ / (1 + (d:ℝ))^2)
    (hr : 1 ≤ r) (hD : 0 ≤ D)
    (h₀ : ∃ l₀ : E d × β → ℝ, (∀ v, Lip δ (fun u => l₀ (u,v))) ∧
      ∀ z, |l z - l₀ z| ≤ ξ)
    (hi : ∀ u, Integrable (fun v => Real.exp (l (u,v))) ν)
    (hq : ∀ z, eval.RunsLE f z (l z) 1) (ha : Latent draw f μ ν l r D) :
    Nonempty (Local.Request (lift eval) (lift draw) f ν μ (field l) δ (2*ξ) r D) := by
  obtain ⟨a,hm,hL,he⟩ := measurable_ideal hδ hl h₀
  obtain ⟨v,N,hv,hN,h⟩ := ha
  let source : Local.Source d β T :=
    ⟨fun u t => v (u,t),fun u t => N (u,t),hv,hN⟩
  refine ⟨⟨fun _ => a,fun _ => source,fun _ =>
    ⟨hδ,h₁,mul_nonneg zero_le_two hξ,hl,hm,hL,he,hi⟩,
    tolerable ht,hr,hD,?_,?_,hl.comp measurable_snd,hv.comp measurable_snd,
    hN.comp measurable_snd,
    {z | draw.raw.CheckedLE f z.2 (v z.2) (N z.2)},
    measurable_snd (draw.raw.checkedLE_measurable hf hv hN),?_,?_,?_⟩⟩
  · intro _ u
    exact ⟨hv.comp (measurable_const.prodMk measurable_id),(h u).2.1⟩
  · intro _ u
    exact (h u).2.2
  · intro _ u
    exact (h u).1.mono fun _ hv' => Routine.toProgram_checkedLE hv'
  · intro x u b
    exact Program.RunsLE.pre (w := (x,u,b)) measurable_snd (Routine.toProgram_runsLE (hq (u,b)))
  · intro x u t ht'
    have hc : draw.raw.CheckedLE f (u,t) (v (u,t)) (N (u,t)) := ht'
    exact Program.RunsLE.pre (w := (x,u,t)) measurable_snd hc.clean

def strip {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (p : Program Q (Unit × X) Y) :
    Routine Q X Y :=
  Routine.ofProgram (p.pre (fun x => ((),x)) (measurable_const.prodMk measurable_id))

omit [Nonempty Q] in
theorem strip_runs {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {p : Program Q (Unit × X) Y} {x : X} {y : Y} {n : ℕ}
    (h : p.RunsLE f ((),x) y n) : (strip p).RunsLE f x y n :=
  Routine.ofProgram_runsLE (Program.RunsLE.pre (g := fun x => ((),x))
    (measurable_const.prodMk measurable_id) h)

/-- The operational code and tape laws are selected before the oracle. -/
def proposal (μ : Measure T) [IsProbabilityMeasure μ]
    (eval : Routine Q (E d × β) ℝ) (draw : Routine Q (E d × T) β)
    (δ : ℝ) : Proposal Q d where
  U := Local.ForwardTape d T
  V := Local.ReverseTape d T
  μ := Local.forwardLaw d μ
  ρ := Local.reverseLaw d μ
  forward := strip (Local.Compile.code (lift eval) (lift draw) δ).forward
  reverse := strip (Local.Compile.code (lift eval) (lift draw) δ).reverse

end LocalVerification
end GaussianTilts.Paper
