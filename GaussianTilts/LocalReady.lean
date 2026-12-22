module

public import GaussianTilts.LocalParameters

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Good tapes for latent subroutines. All sections have full measure for
every fixed prefix and endpoint, even on branches that fail a later test. -/

variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]
  {oracle : Program A (X × Space d × β) ℝ} {draw : Program A (X × Space d × T) β}
  {f : A → ℝ} {ν : Measure β} {μ : Measure T} {l : X → Space d → β → ℝ}
  {δ ξ r B : ℝ}

theorem section_left {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {p : U × V → Prop} (hp : MeasurableSet {z | p z}) (x : U) :
    MeasurableSet {y | p (x,y)} := hp.preimage
      (show Measurable (fun y : V => (x,y)) from measurable_const.prodMk measurable_id)

theorem full_after {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {Q : Measure V} [SFinite Q] {p : U × V → Prop}
    (hp : MeasurableSet {z | p z}) (h : ∀ x, ∀ᵐ y ∂Q, p (x,y)) :
    ∀ᵐ z ∂P.prod Q, p z :=
  (Measure.ae_prod_iff_ae_ae hp).mpr (Eventually.of_forall h)

theorem reverse_full {p : ReverseTape d T → Prop} (hp : MeasurableSet {z | p z})
    (he : ∀ z, p (.inl z)) (hb : ∀ i, ∀ᵐ z ∂branchLaw d i μ, p (enter d i z)) :
    ∀ᵐ z ∂reverseLaw d μ, p z := by
  refine Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨?_,?_⟩) _
  · exact (ae_map_iff measurable_inl.aemeasurable hp).mpr (Eventually.of_forall he)
  · refine ae_finsetSum_measure_iff.mpr fun i _ => Measure.ae_smul_measure ?_ _
    exact (ae_map_iff (enter_measurable d i).aemeasurable hp).mpr (hb i)

namespace Request
variable (D : Request oracle draw f ν μ l δ ξ r B)

def forwardReady : Set (X × Space d × ForwardTape d T) :=
  {z | (z.1,initialCenter (z.2.1,z.2.2.1) (lastLevel d) z.2.2.2.1,z.2.2.2.2.1) ∈ D.ready}

def branchReady (i : ℕ) : Set (X × BranchTape d i T) :=
  {z | (z.1,proposalCenter z.2.2.1 i,z.2.2.2.1) ∈ D.ready ∧
       (z.1,initialCenter ((D.source z.1).branchJoint (l z.1) δ i z.2).1 i z.2.1,
        (tailOf z.2).1) ∈ D.ready}

def reverseReady : Set (X × ReverseTape d T) :=
  {z | Sum.elim (fun _ => True) (fun x => (z.1,x.2) ∈ D.branchReady x.1) z.2}

theorem forwardReady_measurable : MeasurableSet D.forwardReady :=
  D.measurableReady.preimage (show Measurable (fun z : X × Space d × ForwardTape d T =>
      (z.1,initialCenter (z.2.1,z.2.2.1) (lastLevel d) z.2.2.2.1,z.2.2.2.2.1)) from
    measurable_fst.prodMk ((initialCenter_measurable (lastLevel d)
      (measurable_snd.fst.prodMk measurable_snd.snd.fst) measurable_snd.snd.snd.fst).prodMk
        measurable_snd.snd.snd.snd.fst))

theorem branchReady_measurable (i : ℕ) : MeasurableSet (D.branchReady i) := by
  have h₁ : Measurable (fun z : X × BranchTape d i T =>
      (z.1,proposalCenter z.2.2.1 i,z.2.2.2.1)) :=
    measurable_fst.prodMk (((proposalCenter_cont i).measurable.comp
      measurable_snd.snd.fst).prodMk measurable_snd.snd.snd.fst)
  have h₂ : Measurable (fun z : X × BranchTape d i T =>
      (z.1,initialCenter ((D.source z.1).branchJoint (l z.1) δ i z.2).1 i z.2.1,
        (tailOf z.2).1)) :=
    measurable_fst.prodMk ((initialCenter_measurable i (D.branchPair_measurable i)
      measurable_snd.fst).prodMk measurable_snd.snd.snd.snd.snd.snd.fst)
  exact (h₁ D.measurableReady).inter (h₂ D.measurableReady)

theorem reverseReady_measurable : MeasurableSet D.reverseReady :=
  joint_reverse_set MeasurableSet.univ D.branchReady_measurable

variable [IsProbabilityMeasure μ]

theorem forward_full (x : X) (w : Space d) :
    ∀ᵐ t ∂forwardLaw d μ, (x,w,t) ∈ D.forwardReady := by
  have hm := section_left (section_left D.forwardReady_measurable x) w
  refine full_after hm fun y => ?_
  have hy := section_left hm y
  refine full_after hy fun j => ?_
  have hj := section_left hy j
  refine (Measure.ae_prod_iff_ae_ae hj).mpr ?_
  filter_upwards [D.full x (initialCenter (w,y) (lastLevel d) j)] with t ht
  exact Eventually.of_forall fun _ => ht

theorem branch_full (x : X) (i : ℕ) :
    ∀ᵐ t ∂branchLaw d i μ, (x,t) ∈ D.branchReady i := by
  have hm := section_left (D.branchReady_measurable i) x
  refine full_after hm fun j => ?_
  have hj := section_left hm j
  refine full_after hj fun z => ?_
  have hz := section_left hj z
  refine (Measure.ae_prod_iff_ae_ae hz).mpr ?_
  filter_upwards [D.full x (proposalCenter z i)] with t ht
  have ht' := section_left hz t
  refine full_after ht' fun V => ?_
  have hV := section_left ht' V
  refine full_after hV fun b => ?_
  have hb := section_left hV b
  refine (Measure.ae_prod_iff_ae_ae hb).mpr ?_
  let v := (D.source x).draw (proposalCenter z i) t
  let p := (rawJoint (l x) δ i j z v V b).1
  filter_upwards [D.full x (initialCenter p i j)] with u hu
  exact Eventually.of_forall fun _ => ⟨ht,hu⟩

theorem reverse_full (x : X) :
    ∀ᵐ t ∂reverseLaw d μ, (x,t) ∈ D.reverseReady :=
  Local.reverse_full (section_left D.reverseReady_measurable x) (fun _ => trivial)
    (D.branch_full x)

end Request
end GaussianTilts.Local
