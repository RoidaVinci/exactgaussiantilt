module

public import GaussianTilts.ChainCharge

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Allocation

/-! Independent products of records. The target weight may be specified
only after the product is assembled, so unknown normalizers can cancel. -/

variable {A Z W F G R S : Type*} [MeasurableSpace A] [MeasurableSpace Z]
  [MeasurableSpace W] [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace R]
  [MeasurableSpace S]

structure ScoreRoutines (A Z F R : Type*) [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableSpace F] [MeasurableSpace R] where
  forward : Program A (Z × F) ℝ
  reverse : Program A R (Result Z)

structure ScoreRoutines.Exec (D : ScoreRoutines A Z F R) (f : A → ℝ)
    (M : Operations Z F R) (P : Measure Z) (μ : Measure F) (ν : Measure R) : Prop where
  forward : ∀ᵐ z ∂P, ∀ᵐ u ∂μ, D.forward.RunsLE f (z,u) (M.S z u) (M.forwardWork z u)
  reverse : ∀ᵐ w ∂ν, D.reverse.RunsLE f w (M.result w) (M.reverseWork w)

def ScoreRoutines.assemble (D : ScoreRoutines A Z F R) (t : Program A Z ℝ) :
    Routines A Z F R := ⟨D.forward,D.reverse,t⟩

theorem ScoreRoutines.Exec.implements {D : ScoreRoutines A Z F R} {f : A → ℝ}
    {M : Operations Z F R} {P : Measure Z} {μ : Measure F} {ν : Measure R} {t : Program A Z ℝ}
    (h : D.Exec f M P μ ν) (ht : ∀ᵐ z ∂P, t.RunsLE f z (M.T z) 2) :
    (D.assemble t).Implements f M P μ ν := ⟨h.forward,h.reverse,ht⟩

def Operations.merge (M : Operations Z F R) (N : Operations W G S)
    (c : ℝ) (hc : 1 ≤ c) (T : Z × W → ℝ) (hT : ∀ z, 0 < T z) (hm : Measurable T) :
    Operations (Z × W) (F × G) (R × S) where
  T := T
  K := c * (M.K * N.K)
  S z t := c * (M.S z.1 t.1 * N.S z.2 t.2)
  state w := (M.state w.1,N.state w.2)
  score w := c * (M.score w.1 * N.score w.2)
  ok := M.ok ×ˢ N.ok
  forwardWork z t := M.forwardWork z.1 t.1 + N.forwardWork z.2 t.2
  reverseWork w := M.reverseWork w.1 + N.reverseWork w.2
  kLower := one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le M.kLower N.kLower)
  tPos := hT
  sPos _ _ := mul_pos (zero_lt_one.trans_le hc) (mul_pos (M.sPos _ _) (N.sPos _ _))
  scorePos _ hw := mul_pos (zero_lt_one.trans_le hc)
    (mul_pos (M.scorePos _ hw.1) (N.scorePos _ hw.2))
  measurableT := hm
  measurableS := measurable_const.mul
    ((M.measurableS.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (N.measurableS.comp (measurable_fst.snd.prodMk measurable_snd.snd)))
  measurableState := (M.measurableState.comp measurable_fst).prodMk
    (N.measurableState.comp measurable_snd)
  measurableScore := measurable_const.mul ((M.measurableScore.comp measurable_fst).mul
    (N.measurableScore.comp measurable_snd))
  measurableOK := M.measurableOK.prod N.measurableOK
  measurableForwardWork :=
    (M.measurableForwardWork.comp (measurable_fst.fst.prodMk measurable_snd.fst)).add
      (N.measurableForwardWork.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  measurableReverseWork := (M.measurableReverseWork.comp measurable_fst).add
    (N.measurableReverseWork.comp measurable_snd)

def mergeResult (c : ℝ) (w : Result Z × Result W) : Result (Z × W) :=
  Sum.elim (fun _ => .inl ()) (fun x =>
    Sum.elim (fun _ => .inl ()) (fun y => .inr ((x.1,y.1),c*(x.2*y.2))) w.2) w.1

theorem mergeResult_m (c : ℝ) : Measurable (mergeResult (Z := Z) (W := W) c) := by
  unfold mergeResult
  refine Program.measurable_cases (W := Result Z × Result W) (A := Unit) (B := Z × ℝ)
    (Z := Result (Z × W)) (e := Prod.fst) (l := fun _ => .inl ())
    (r := fun z => Sum.elim (fun _ => .inl ())
      (fun y => .inr ((z.2.1,y.1),c*(z.2.2*y.2))) z.1.2) measurable_fst measurable_const ?_
  exact Program.measurable_cases (W := (Result Z × Result W) × (Z × ℝ)) (A := Unit)
    (B := W × ℝ) (Z := Result (Z × W)) (e := fun z => z.1.2)
    (l := fun _ => .inl ()) (r := fun z => .inr ((z.1.2.1,z.2.1),c*(z.1.2.2*z.2.2)))
    measurable_fst.snd measurable_const (by fun_prop)

def ScoreRoutines.merge (D : ScoreRoutines A Z F R) (E : ScoreRoutines A W G S) (c : ℝ) :
    ScoreRoutines A (Z × W) (F × G) (R × S) where
  forward := ((D.forward.pre (fun p => (p.1.1,p.2.1)) (measurable_fst.fst.prodMk measurable_snd.fst)).pair
    (E.forward.pre (fun p => (p.1.2,p.2.2)) (measurable_fst.snd.prodMk measurable_snd.snd))).post
      (fun p => c*(p.1*p.2)) (by fun_prop)
  reverse := ((D.reverse.pre Prod.fst measurable_fst).pair
    (E.reverse.pre Prod.snd measurable_snd)).post (mergeResult c) (mergeResult_m c)

variable {M : Operations Z F R} {N : Operations W G S}
  {c : ℝ} {T : Z × W → ℝ}

theorem Operations.result_merge (M : Operations Z F R) (N : Operations W G S)
    (hc : 1 ≤ c) (hT : ∀ z, 0 < T z) (hm : Measurable T) (w : R × S) :
    (M.merge N c hc T hT hm).result w = mergeResult c (M.result w.1,N.result w.2) := by
  classical
  by_cases h₁ : w.1 ∈ M.ok <;> by_cases h₂ : w.2 ∈ N.ok <;>
    simp [result,merge,mergeResult,h₁,h₂,exposed]

variable {P : Measure Z} {Q : Measure W} {μ : Measure F} {η : Measure G}
  {ν : Measure R} {σ : Measure S}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure η] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]

theorem ScoreRoutines.Exec.merge [Nonempty A]
    {D : ScoreRoutines A Z F R} {E : ScoreRoutines A W G S} {f : A → ℝ}
    (hD : D.Exec f M P μ ν) (hE : E.Exec f N Q η σ)
    (hc : 1 ≤ c) (hT : ∀ z, 0 < T z) (hm : Measurable T) :
    (D.merge E c).Exec f (M.merge N c hc T hT hm) (P.prod Q) (μ.prod η) (ν.prod σ) := by
  constructor
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hD.forward,
      measurePreserving_snd.quasiMeasurePreserving.ae hE.forward] with z hz hw
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hz,
      measurePreserving_snd.quasiMeasurePreserving.ae hw] with t ht hu
    have h₁ := Program.RunsLE.pre (g := fun p : (Z × W) × (F × G) => (p.1.1,p.2.1))
      (w := (z,t)) (measurable_fst.fst.prodMk measurable_snd.fst) ht
    have h₂ := Program.RunsLE.pre (g := fun p : (Z × W) × (F × G) => (p.1.2,p.2.2))
      (w := (z,t)) (measurable_fst.snd.prodMk measurable_snd.snd) hu
    exact (h₁.pair h₂).post (g := fun p => c*(p.1*p.2)) (by fun_prop)
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hD.reverse,
      measurePreserving_snd.quasiMeasurePreserving.ae hE.reverse] with w hw hv
    rw [Operations.result_merge]
    have h₁ := Program.RunsLE.pre (w := w) measurable_fst hw
    have h₂ := Program.RunsLE.pre (w := w) measurable_snd hv
    exact (h₁.pair h₂).post (mergeResult_m c)

end GaussianTilts.Allocation
