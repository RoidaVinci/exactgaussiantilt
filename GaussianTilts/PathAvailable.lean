module

public import GaussianTilts.ChainExecution
public import GaussianTilts.PathFull
public import GaussianTilts.PathEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Path
variable {d : ℕ} {B ξ r s t a L C : ℝ}

variable {Z W U V : Type} [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace U] [MeasurableSpace V] {P : Measure Z} {Q : Measure W}
  {e : Space d × Z → Space d} {j : Space d × W → Space d}
  {L' C' : ℝ}

/-- Complete the partially sampled path by an independent Gaussian suffix.
The transition identity is stated in a form directly closed under composition. -/
def GaussianMove (P : Measure Z) (e : Space d × Z → Space d) (B s t : ℝ) : Prop :=
  ∀ x (ψ : Space d → ℝ≥0∞), Measurable ψ →
    (∫⁻ z, ∫⁻ v, ψ (shift B t (e (x,z)) v) ∂gaussian d ∂P) =
      ∫⁻ v, ψ (shift B s x v) ∂gaussian d

def via (e : Space d × Z → Space d) (j : Space d × W → Space d)
    (t : Space d × Z × W) := j (e (t.1,t.2.1),t.2.2)

theorem via_meas (he : Measurable e) (hj : Measurable j) : Measurable (via e j) :=
  hj.comp ((he.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)

theorem GaussianMove.seq [IsProbabilityMeasure Q] (h : GaussianMove P e B s a)
    (h' : GaussianMove Q j B a t) (he : Measurable e) (hj : Measurable j) :
    GaussianMove (P.prod Q) (via e j) B s t := by
  intro x ψ hψ
  have hi : Measurable (fun u : (Z × W) × Space d => ψ (shift B t (via e j (x,u.1)) u.2)) :=
    hψ.comp (shift_m _ _ ((via_meas he hj).comp
      (measurable_const.prodMk measurable_fst)) measurable_snd)
  have hk : Measurable (fun u => ∫⁻ v, ψ (shift B t (via e j (x,u)) v) ∂gaussian d) :=
    hi.lintegral_prod_right'
  rw [lintegral_prod _ hk.aemeasurable,← h x ψ hψ]
  exact lintegral_congr fun z => h' (e (x,z)) ψ hψ

theorem Segment.gaussianMove {h n : ℝ} (H : Segment B s h n) (d : ℕ) :
    GaussianMove (gaussian d) (Function.uncurry (move B h)) B s (s+h) := by
  intro x ψ hψ
  have hm : Measurable (fun z : Space d × Space d => shift B (s+h) (move B h x z.1) z.2) :=
    shift_m _ _ (move_m _ _ measurable_const measurable_fst) measurable_snd
  have hs : Measurable (shift B s x) := shift_m _ _ measurable_const measurable_id
  have hk : Measurable (fun z : Space d × Space d => ψ (shift B (s+h) (move B h x z.1) z.2)) :=
    hψ.comp hm
  have ht := congrArg (fun μ => ∫⁻ z, ψ z ∂μ) (H.transition x)
  rw [lintegral_map hψ hm, lintegral_map hψ hs,lintegral_prod _ hk.aemeasurable] at ht
  exact ht

theorem GaussianMove.endpoint (hB : 0 < B) (he : Measurable e)
    (h : GaussianMove P e B 0 B) :
    MeasurePreserving (fun z => e (0,z)) P (gaussian d) := by
  have hm : Measurable (fun z => e (0,z)) := he.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm,Measure.ext_of_lintegral _ (fun ψ hψ => ?_)⟩
  rw [lintegral_map hψ hm]
  simpa [shift,div_self hB.ne'] using h 0 ψ hψ

def increment (f : Space d → ℝ) (e : Space d × Z → Space d) (B s t L : ℝ)
    (x : Space d) (z : Z) := F f B t (e (x,z)) - F f B s x - L

/-- A single pair of programs realizes an entire path interval uniformly
over all prefixes and all admissible oracles. L controls both log loss and
log reverse mass. C bounds the reverse cost and the fresh replay cost. -/
def Available (d : ℕ) (B ξ r s t L C : ℝ) : Prop :=
  ∃ (Z U V : Type) (_ : MeasurableSpace Z) (_ : MeasurableSpace U) (_ : MeasurableSpace V)
    (_ : Inhabited Z) (_ : StandardBorelSpace Z) (_ : StandardBorelSpace U)
    (_ : StandardBorelSpace V) (P : Measure Z) (μ : Measure U) (ν : Measure V)
    (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
    (e : Space d × Z → Space d) (D : Chain.Code (Space d) (Space d) Z U V),
    Measurable e ∧ GaussianMove P e B s t ∧
    ∀ (f : Space d → ℝ), IsObserved B ξ f →
      ∃ M : Chain.Model (Space d) Z U V,
        Nonempty (Chain.Execution D f M μ ν) ∧ M.Law P μ ν ∧ M.K ≤ Real.exp L ∧
        M.Log μ (increment f e B s t L) ∧ M.Cost μ ν r C

theorem Available.mono (h : Available d B ξ r s t L C) (hL : L ≤ L') (hC : C ≤ C') :
    Available d B ξ r s t L' C' := by
  obtain ⟨Z,U,V,mZ,mU,mV,iZ,bZ,bU,bV,P,μ,ν,pP,pμ,pν,e,D,he,hg,h⟩ := h
  refine ⟨Z,U,V,mZ,mU,mV,iZ,bZ,bU,bV,P,μ,ν,pP,pμ,pν,e,D,he,hg,fun f hf => ?_⟩
  obtain ⟨M,H,h₁,h₂,h₃,h₄⟩ := h f hf
  exact ⟨M,H,h₁,h₂.trans (Real.exp_le_exp.mpr hL),h₃.mono (fun _ _ => sub_le_sub_left hL _),
    h₄.mono hC⟩

theorem Available.add (hr : 1 ≤ r) (h : Available d B ξ r s a L C)
    (h' : Available d B ξ r a t L' C') :
    Available d B ξ r s t (L+L') (C+C') := by
  obtain ⟨Z,U,V,mZ,mU,mV,iZ,bZ,bU,bV,P,μ,ν,pP,pμ,pν,e,D,he,hg,h⟩ := h
  obtain ⟨W,U',V',mW,mU',mV',iW,bW,bU',bV',Q,μ',ν',pQ,pμ',pν',j,E,hj,hg',h'⟩ := h'
  refine ⟨Z × W,U × U',V × V',inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,P.prod Q,μ.prod μ',ν.prod ν',
    inferInstance,inferInstance,inferInstance,via e j,D.seq E e he,via_meas he hj,
    hg.seq hg' he hj,fun f hf => ?_⟩
  obtain ⟨M,⟨u⟩,h₁,h₂,h₃,h₄⟩ := h f hf
  obtain ⟨N,⟨v⟩,h₁',h₂',h₃',h₄'⟩ := h' f hf
  refine ⟨M.seq N e he,⟨u.seq v he⟩,h₁.seq h₁' he,?_,?_,h₄.seq h₄' hr he⟩
  · rw [Real.exp_add]
    exact mul_le_mul h₂ h₂' N.kPos.le (Real.exp_pos _).le
  · exact (h₃.seq h₃' he).mono fun x z => le_of_eq (by unfold increment via; ring)

end Path
end GaussianTilts
