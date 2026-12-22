module

public import GaussianTilts.ChainCharge

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Chain
variable {A X Z F R : Type} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R} {r : ℝ}

/-- Programs are chosen before the oracle, with no input containing the
unknown normalization. The prefix x is an ordinary observable parameter. -/
structure Code (A X Z F R : Type) [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R] where
  forward : Program A (X × Z × F) ℝ
  reverse : Program A (X × R) (Result Z)

/-- The measurable description of a single application, for a fixed oracle. -/
structure Model (X Z F R : Type) [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace F] [MeasurableSpace R] where
  K : ℝ
  score : X × Z × F → ℝ
  result : X × R → Result Z
  fw : X × Z × F → ℕ
  rw : X × R → ℕ
  kLower : 1 ≤ K
  pos : ∀ p, 0 < score p
  good : ∀ p z s, result p = .inr (z,s) → 0 < s
  ms : Measurable score
  mr : Measurable result
  mf : Measurable fw
  mw : Measurable rw

structure Execution (D : Code A X Z F R) (f : A → ℝ) (M : Model X Z F R)
    (μ : Measure F) (ν : Measure R) where
  fr : Set (X × Z × F)
  rr : Set (X × R)
  mfr : MeasurableSet fr
  mrr : MeasurableSet rr
  aeF : ∀ x z, ∀ᵐ t ∂μ, (x,z,t) ∈ fr
  aeR : ∀ x, ∀ᵐ t ∂ν, (x,t) ∈ rr
  runF : ∀ p ∈ fr, D.forward.RunsLE f p (M.score p) (M.fw p)
  runR : ∀ p ∈ rr, D.reverse.RunsLE f p (M.result p) (M.rw p)

def test (ψ : Z × ℝ → ℝ≥0∞) : Result Z → ℝ≥0∞ := Sum.elim (fun _ => 0) ψ

theorem test_meas {ψ : Z × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable (test ψ) := measurable_const.sumElim hψ

def fst [Inhabited Z] : Result Z → Z := Sum.elim (fun _ => default) Prod.fst
def snd : Result Z → ℝ := Sum.elim (fun _ => 1) Prod.snd
def success : Set (Result Z) := {a | Sum.elim (fun _ => False) (fun _ => True) a}

theorem fst_meas [Inhabited Z] : Measurable (fst (Z:=Z)) :=
  measurable_const.sumElim measurable_fst

theorem snd_meas : Measurable (snd (Z:=Z)) :=
  measurable_const.sumElim measurable_snd

theorem success_meas : MeasurableSet (success (Z:=Z)) := by
  have hm : Measurable (Sum.elim (fun _ : Unit => false) (fun _ : Z × ℝ => true)) :=
    measurable_const.sumElim measurable_const
  convert hm (measurableSet_singleton true) using 1
  ext a
  cases a <;> simp [success]

section
omit [MeasurableSpace Z]
@[simp] theorem success_left (a : Unit) : (Sum.inl a : Result Z) ∉ success := id
@[simp] theorem success_right (b : Z × ℝ) : (Sum.inr b : Result Z) ∈ success := trivial
@[simp] theorem fst_right [Inhabited Z] (z : Z) (s : ℝ) : fst (.inr (z,s)) = z := rfl
@[simp] theorem snd_right (z : Z) (s : ℝ) : snd (.inr (z,s)) = s := rfl
@[simp] theorem test_left (ψ : Z × ℝ → ℝ≥0∞) (u : Unit) : test ψ (.inl u) = 0 := rfl
@[simp] theorem test_right (ψ : Z × ℝ → ℝ≥0∞) (z : Z) (s : ℝ) :
    test ψ (.inr (z,s)) = ψ (z,s) := rfl
end

namespace Model
variable (M : Model X Z F R)

def S (x : X) (z : Z) (u : F) := M.score (x,z,u)
def output (x : X) (v : R) := M.result (x,v)
def forwardWork (x : X) (z : Z) (u : F) := M.fw (x,z,u)
def reverseWork (x : X) (v : R) := M.rw (x,v)

theorem kPos : 0 < M.K := zero_lt_one.trans_le M.kLower
theorem S_meas (x : X) : Measurable (Function.uncurry (M.S x)) :=
  M.ms.comp (measurable_const.prodMk measurable_id)
theorem output_meas (x : X) : Measurable (M.output x) :=
  M.mr.comp (measurable_const.prodMk measurable_id)
theorem forwardWork_meas (x : X) : Measurable (Function.uncurry (M.forwardWork x)) :=
  M.mf.comp (measurable_const.prodMk measurable_id)
theorem reverseWork_meas (x : X) : Measurable (M.reverseWork x) :=
  M.mw.comp (measurable_const.prodMk measurable_id)

def Law (P : Measure Z) (μ : Measure F) (ν : Measure R) : Prop :=
  ∀ (x : X) (ψ : Z × ℝ → ℝ≥0∞), Measurable ψ →
    (∫⁻ v, test ψ (M.output x v) ∂ν) =
      ∫⁻ z, ∫⁻ u, ENNReal.ofReal (M.S x z u / M.K) * ψ (z,M.S x z u) ∂μ ∂P

def Log (μ : Measure F) (L : X → Z → ℝ) : Prop :=
  ∀ x z, Integrable (fun t => Real.log (M.S x z t)) μ ∧
    L x z ≤ ∫ t, Real.log (M.S x z t) ∂μ

variable [Inhabited Z]

def ops (x : X) : Operations Z F R where
  T := fun _ => 1
  K := M.K
  S := M.S x
  state := fst ∘ M.output x
  score := snd ∘ M.output x
  ok := M.output x ⁻¹' success
  forwardWork := M.forwardWork x
  reverseWork := M.reverseWork x
  kLower := M.kLower
  tPos := fun _ => zero_lt_one
  sPos := fun _ _ => M.pos _
  scorePos v h := by
    change M.result (x,v) ∈ success at h
    change 0 < snd (M.result (x,v))
    cases he : M.result (x,v) with
    | inl a => exact (success_left a (he ▸ h)).elim
    | inr p => exact M.good _ _ _ he
  measurableT := measurable_const
  measurableS := M.S_meas x
  measurableState := fst_meas.comp (M.output_meas x)
  measurableScore := snd_meas.comp (M.output_meas x)
  measurableOK := success_meas.preimage (M.output_meas x)
  measurableForwardWork := M.forwardWork_meas x
  measurableReverseWork := M.reverseWork_meas x

theorem ops_result (x : X) (v : R) : (M.ops x).result v = M.output x v := by
  classical
  simp only [Operations.result,Operations.exposed,ops,Function.comp_apply,Set.mem_preimage]
  cases M.output x v with
  | inl a => simp
  | inr p => rcases p with ⟨z,s⟩; simp

end Model
end Chain
end GaussianTilts
