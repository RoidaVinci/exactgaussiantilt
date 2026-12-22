module

public import GaussianTilts.PathMomentBase
public import GaussianTilts.PathLocal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! An interval stores the complete increments, its endpoint map and its
actual chain model. The estimate is uniform in the starting position. -/

open Allocation GaussianTilts.Path

structure Part (d : ℕ) where
  Z : Type
  Fwd : Type
  Rev : Type
  [msZ : MeasurableSpace Z]
  [msF : MeasurableSpace Fwd]
  [msR : MeasurableSpace Rev]
  [inh : Inhabited Z]
  P : Measure Z
  μ : Measure Fwd
  [probP : IsProbabilityMeasure P]
  [probμ : IsProbabilityMeasure μ]
  e : Space d × Z → Space d
  he : Measurable e
  M : Chain.Model (Space d) Z Fwd Rev

attribute [instance] Part.msZ Part.msF Part.msR Part.inh Part.probP Part.probμ

variable {d : ℕ} {B s t u h n ξ a b r D : ℝ}
  {f : Space d → ℝ} {X Y : Part d}

namespace Part

def seq (X Y : Part d) : Part d where
  Z := X.Z × Y.Z
  Fwd := X.Fwd × Y.Fwd
  Rev := X.Rev × Y.Rev
  P := X.P.prod Y.P
  μ := X.μ.prod Y.μ
  e := via X.e Y.e
  he := via_meas X.he Y.he
  M := X.M.seq Y.M X.e X.he

def delta (X : Part d) (f : Space d → ℝ) (B s t : ℝ) (x : Space d) (z : X.Z) :=
  F f B t (X.e (x,z)) - F f B s x

theorem delta_meas (X : Part d) (hf : Measurable f) (B s t : ℝ) :
    Measurable (Function.uncurry (X.delta f B s t)) :=
  ((F_m hf _ _).comp X.he).sub ((F_m hf _ _).comp measurable_fst)

structure Bound (X : Part d) (f : Space d → ℝ) (B s t a : ℝ) : Prop where
  move : GaussianMove X.P X.e B s t
  moment : ∀ x, Moment X.P X.μ (X.M.S x) (X.delta f B s t x) a

theorem Bound.mono (H : X.Bound f B s t a) (hab : a ≤ b) :
    X.Bound f B s t b :=
  ⟨H.move,fun x => (H.moment x).mono hab⟩

set_option maxHeartbeats 800000 in
theorem Bound.seq (H : X.Bound f B s u a) (J : Y.Bound f B u t b) (hf : Measurable f) :
    (X.seq Y).Bound f B s t (a+b) := by
  refine ⟨H.move.seq J.move X.he Y.he,fun x => ?_⟩
  let y := fun z : X.Z => X.e (x,z)
  have hy : Measurable y := X.he.comp (measurable_const.prodMk measurable_id)
  have he : (X.seq Y).delta f B s t x =
      fun z : X.Z × Y.Z => X.delta f B s u x z.1 + Y.delta f B u t (y z.1) z.2 := by
    funext z
    change F f B t (Y.e (y z.1,z.2)) - F f B s x =
      (F f B u (y z.1) - F f B s x) + (F f B t (Y.e (y z.1,z.2)) - F f B u (y z.1))
    exact (sub_add_sub_cancel' _ _ _).symm
  rw [he]
  exact (H.moment x).seq (V := fun z => Y.M.S (y z)) (j := fun z => Y.delta f B u t (y z))
    (Q := Y.P) (ν := Y.μ) (fun z => J.moment (y z)) (X.M.S_meas x)
    ((X.delta_meas hf B s u).comp (measurable_const.prodMk measurable_id))
    (Y.M.ms.comp ((hy.comp measurable_fst).prodMk measurable_snd))
    ((Y.delta_meas hf B u t).comp ((hy.comp measurable_fst).prodMk measurable_snd))

def endpoint (X : Part d) (z : X.Z) := X.e (0,z)

theorem endpoint_meas (X : Part d) : Measurable X.endpoint :=
  X.he.comp (measurable_const.prodMk measurable_id)

def finalLog (X : Part d) (f : Space d → ℝ) (z : X.Z) := f (X.endpoint z) - logZ f

theorem finalLog_meas (X : Part d) (hf : Measurable f) : Measurable (X.finalLog f) :=
  (hf.comp X.endpoint_meas).sub measurable_const

theorem Bound.endpointLaw (H : X.Bound f B 0 B a) (hB : 0 < B) :
    MeasurePreserving X.endpoint X.P (gaussian d) := H.move.endpoint hB X.he

theorem Bound.finalMoment (H : X.Bound f B 0 B a) (hB : 0 < B) :
    Moment X.P X.μ (X.M.ops 0).S (X.finalLog f) a := by
  have he : X.delta f B 0 B 0 = X.finalLog f := by
    funext z
    rw [delta,F_final f hB,F_zero]
    rfl
  rw [← he]
  exact H.moment 0

/-- The full path second moment from equation pathmoment. -/
theorem Bound.pathmoment (H : X.Bound f B 0 B a) (hB : 0 < B) (hf : Measurable f) :
    Integrable (fun p => X.M.S 0 p.1 p.2 ^ 2 / Real.exp (f (X.endpoint p.1) - logZ f))
      (X.P.prod X.μ) ∧
    (∫ p, X.M.S 0 p.1 p.2 ^ 2 / Real.exp (f (X.endpoint p.1) - logZ f)
      ∂X.P.prod X.μ) ≤ Real.exp a := by
  have he := (H.finalMoment hB).integral (X.M.S_meas 0) (X.finalLog_meas hf)
  simpa only [Chain.Model.ops,finalLog,Real.exp_neg,div_eq_mul_inv,mul_comm] using he

end Part

end GaussianTilts.PathMoment
