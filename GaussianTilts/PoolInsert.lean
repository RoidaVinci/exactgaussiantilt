module

public import GaussianTilts.PoolOrbitIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Plan
variable {p : Plan} {j : ℕ} {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

theorem update_law (μ : Measure Ω) [IsProbabilityMeasure μ] (i : p.Slot j) :
    MeasurePreserving
      (fun z : Ω × (p.Slot j → Ω) => Function.update z.2 i z.1)
      (μ.prod (p.law j μ)) (p.law j μ) := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option (p.Slot j) => Ω)
  have he : MeasurePreserving e.symm ((p.law j μ).prod μ)
      (Measure.pi (fun _ : Option (p.Slot j) => μ)) :=
    ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd (fun _ => μ)⟩
  let swapI := Equiv.swap (none : Option (p.Slot j)) (some i)
  have hp := (measurePreserving_fst (ν:=μ)).comp
    (he.symm.comp ((Allocation.reindex μ swapI).comp he))
  convert hp.comp (Measure.measurePreserving_swap (μ:=μ) (ν:=p.law j μ)) using 1
  ext z l
  change Function.update z.2 i z.1 l = e.symm z.swap (swapI (some l))
  rw [Function.update_apply,show swapI = Equiv.swap none (some i) from rfl,
    Equiv.swap_apply_def]
  by_cases hl : l = i
  · subst l
    simp only [reduceCtorEq,↓reduceIte]
    exact (congrArg Prod.snd (e.apply_symm_apply z.swap)).symm
  · simp only [hl,Option.some.injEq,reduceCtorEq,↓reduceIte]
    exact (congrArg (fun t => t.1 l) (e.apply_symm_apply z.swap)).symm

theorem update_m {x : X → p.Slot j → Ω} {t : X → Ω} (hx : Measurable x)
    (ht : Measurable t) (i : p.Slot j) :
    Measurable (fun z => Function.update (x z) i (t z)) := by
  apply Measurable.of_eval
  intro l
  by_cases hl : l = i
  · subst l
    simpa using ht
  · simp only [Function.update_of_ne hl]
    exact hx.eval

namespace Valid

def fill (hp : p.Valid) (j : ℕ) (s t : Ω) (x : p.Slot j → Ω) :=
  Function.update (Function.update x (hp.partner j) t) (hp.first j) s

theorem fill_m (hp : p.Valid) {s t : X → Ω} {x : X → p.Slot j → Ω}
    (hs : Measurable s) (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun u => hp.fill j (s u) (t u) (x u)) :=
  update_m (update_m hx ht _) hs _

theorem fill_law (hp : p.Valid) (j : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Ω × Ω × (p.Slot j → Ω) => hp.fill j z.1 z.2.1 z.2.2)
      (μ.prod (μ.prod (p.law j μ))) (p.law j μ) :=
  (update_law μ (hp.first j)).comp
    ((MeasurePreserving.id μ).prod (update_law μ (hp.partner j)))

omit [MeasurableSpace Ω] in
theorem fill_sample (hp : p.Valid) (j : ℕ) (Y : Ω → ℝ) (s t : Ω) (x : p.Slot j → Ω) :
    p.sample j Y (hp.fill j s t x) =
      hp.fill j (Y s) (Y t) (p.sample j Y x) := by
  ext i
  simp only [sample,Function.comp_apply,fill,Function.update_apply]
  split <;> first | rfl | split <;> rfl

omit [MeasurableSpace Ω] in
theorem fill_zero (hp : p.Valid) (s t t' : Ω) (x : p.Slot 0 → Ω) :
    hp.fill 0 s t x = hp.fill 0 s t' x := by
  simp [fill,partner]

omit [MeasurableSpace Ω] in
@[simp] theorem fill_first (hp : p.Valid) (j : ℕ) (s t : Ω) (x : p.Slot j → Ω) :
    hp.fill j s t x (hp.first j) = s := by simp [fill]

omit [MeasurableSpace Ω] in
@[simp] theorem fill_partner (hp : p.Valid) (j : ℕ) (s t : Ω) (x : p.Slot (j+1) → Ω) :
    hp.fill (j+1) s t x (hp.partner (j+1)) = t := by
  simp [fill,(hp.distinct j).symm]

theorem available_fill (hp : p.Valid) (j : ℕ) (T s t : ℝ) (x : p.Scores j) :
    hp.available T j (hp.fill j s t x) = s*p.keep j T s t := by
  cases j with
  | zero => simp [available,keep]
  | succ j => simp [available]

theorem fill_pos (hp : p.Valid) (j : ℕ) {s t : ℝ} {x : p.Scores j} (hs : 0 < s)
    (ht : 0 < t) (hx : ∀ i, 0 < x i) (i : p.Slot j) :
    0 < hp.fill j s t x i := by
  simp only [fill,Function.update_apply]
  split
  · exact hs
  split
  · exact ht
  · exact hx i

end Valid
end Plan

end GaussianTilts.Paper.Balanced.Wrapper
