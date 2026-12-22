module

public import GaussianTilts.ChainIdentity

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
variable {Y W G T : Type} [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace G] [MeasurableSpace T]
  {Q : Measure W} {μG : Measure G} {νT : Measure T}

section
omit [MeasurableSpace Z] [MeasurableSpace W]

def pair : Result Z → Result W → Result (Z × W)
  | .inr (z,a), .inr (w,b) => .inr ((z,w),a*b)
  | _, _ => .inl ()

@[simp] theorem pair_left (u : Unit) (v : Result W) : pair (Sum.inl u : Result Z) v =
    .inl () := by cases v <;> rfl

@[simp] theorem pair_right (u : Result Z) (v : Unit) : pair u (Sum.inl v : Result W) =
    .inl () := by cases u <;> rfl

@[simp] theorem pair_ok (z : Z) (a : ℝ) (w : W) (b : ℝ) :
    pair (.inr (z,a)) (.inr (w,b)) = .inr ((z,w),a*b) := rfl

@[simp] theorem pair_success (u : Result Z) (v : Result W) :
    pair u v ∈ success ↔ u ∈ success ∧ v ∈ success := by
  rcases u with a|⟨z,a⟩ <;> rcases v with b|⟨w,b⟩ <;> simp

theorem pair_fst [Inhabited Z] [Inhabited W] {u : Result Z} {v : Result W}
    (h : pair u v ∈ success) : fst (pair u v) = (fst u, fst v) := by
  rcases u with a|⟨z,a⟩ <;> rcases v with b|⟨w,b⟩ <;> simp_all

end

theorem pair_meas {u : A → Result Z} {v : A → Result W} (hu : Measurable u)
    (hv : Measurable v) : Measurable (fun a => pair (u a) (v a)) := by
  let g := fun t : (A × (Z × ℝ)) × (W × ℝ) =>
    (Sum.inr ((t.1.2.1,t.2.1),t.1.2.2*t.2.2) : Result (Z × W))
  have hg : Measurable g := measurable_inr.comp
    ((measurable_fst.snd.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.snd.mul measurable_snd.snd))
  have h := Program.measurable_cases (l := fun _ => (Sum.inl () : Result (Z × W)))
    hu measurable_const (Program.measurable_cases
      (l := fun _ => (Sum.inl () : Result (Z × W)))
      (hv.comp measurable_fst) measurable_const hg)
  convert h using 1
  funext a
  simp only [Function.comp_apply]
  cases u a <;> cases v a <;> rfl

namespace Model
variable [Inhabited Z] (M : Model X Z F R) (N : Model Y W G T)

def next (b : X × Z → Y) (x : X) (v : R) := b (x,fst (M.output x v))

theorem next_meas {b : X × Z → Y} (hb : Measurable b) :
    Measurable (Function.uncurry (M.next b)) :=
  hb.comp (measurable_fst.prodMk (fst_meas.comp M.mr))

omit [Inhabited Z] in
theorem output_good {x : X} {v : R} {z : Z} {s : ℝ} (h : M.output x v = .inr (z,s)) :
    0 < s := M.good _ _ _ h

/-- Sequential composition. The next prefix is computed from the actual
successful state. The cost upper bound charges the suffix even on failure. -/
def seq (b : X × Z → Y) (hb : Measurable b) : Model X (Z × W) (F × G) (R × T) where
  K := M.K*N.K
  score t := M.S t.1 t.2.1.1 t.2.2.1 * N.S (b (t.1,t.2.1.1)) t.2.1.2 t.2.2.2
  result t := pair (M.output t.1 t.2.1) (N.output (M.next b t.1 t.2.1) t.2.2)
  fw t := M.forwardWork t.1 t.2.1.1 t.2.2.1 + N.forwardWork (b (t.1,t.2.1.1)) t.2.1.2 t.2.2.2
  rw t := M.reverseWork t.1 t.2.1 + N.reverseWork (M.next b t.1 t.2.1) t.2.2
  kLower := one_le_mul_of_one_le_of_one_le M.kLower N.kLower
  pos t := mul_pos (M.pos _) (N.pos _)
  good t w a h := by
    cases he : M.output t.1 t.2.1 with
    | inl _ => simp [he] at h
    | inr q =>
      obtain ⟨z,c⟩ := q
      cases he' : N.output (M.next b t.1 t.2.1) t.2.2 with
      | inl _ => simp [he'] at h
      | inr u =>
        obtain ⟨w',c'⟩ := u
        simp only [he,he',pair_ok,Sum.inr.injEq,Prod.mk.injEq] at h
        rw [← h.2]
        exact mul_pos (M.output_good he) (N.output_good he')
  ms := (M.ms.comp (measurable_fst.prodMk
    (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst))).mul
    (N.ms.comp ((hb.comp (measurable_fst.prodMk measurable_snd.fst.fst)).prodMk
      (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)))
  mr := pair_meas (M.mr.comp (measurable_fst.prodMk measurable_snd.fst))
    (N.mr.comp (((M.next_meas hb).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd))
  mf := (M.mf.comp (measurable_fst.prodMk
    (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst))).add
    (N.mf.comp ((hb.comp (measurable_fst.prodMk measurable_snd.fst.fst)).prodMk
      (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)))
  mw := (M.mw.comp (measurable_fst.prodMk measurable_snd.fst)).add
    (N.mw.comp (((M.next_meas hb).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd))

end Model
end Chain
end GaussianTilts
