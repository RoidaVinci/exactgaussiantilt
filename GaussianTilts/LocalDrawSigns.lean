module

public import GaussianTilts.LocalTapes

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Explicit biased signs from independent uniforms. A fair bit chooses
between the plain and biased trials. -/

open scoped Classical
variable {m : ℕ}

def chance (u : ℝ) := Real.exp u / (2 * Real.cosh u)
def coin (p u : ℝ) : Bool := if u ∈ Set.Ioc 0 p then true else false
def sampleSigns (u : Fin m → ℝ) (x : Fin m → ℝ) : Signs m :=
  fun i => coin (chance (u i)) (x i)
def drawSigns (u : Fin m → ℝ) (t : SignTape m) :=
  if t.1 then sampleSigns u t.2.2 else t.2.1

theorem chance_valid (u : ℝ) : chance u ∈ Set.Icc (0:ℝ) 1 := by
  have hc := Real.cosh_pos u
  rw [chance, Set.mem_Icc]
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-u)]

@[fun_prop] theorem chance_measurable : Measurable chance := by unfold chance; fun_prop

theorem coin_measurable {Ω : Type*} [MeasurableSpace Ω] {p u : Ω → ℝ}
    (hp : Measurable p) (hu : Measurable u) :
    Measurable (fun x => coin (p x) (u x)) :=
  Measurable.ite ((measurableSet_lt measurable_const hu).inter (measurableSet_le hu hp))
    measurable_const measurable_const

theorem sampleSigns_measurable {Ω : Type*} [MeasurableSpace Ω] {u x : Ω → Fin m → ℝ}
    (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun t => sampleSigns (u t) (x t)) :=
  Measurable.of_eval fun _ => coin_measurable
    (chance_measurable.comp hu.eval) hx.eval

theorem drawSigns_measurable {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Fin m → ℝ} {x : Ω → SignTape m}
    (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun t => drawSigns (u t) (x t)) :=
  Measurable.ite (hx.fst (measurableSet_singleton true)) (sampleSigns_measurable hu hx.snd.snd)
    hx.snd.fst

theorem coin_true (p : ℝ) : coin p ⁻¹' {true} = Set.Ioc 0 p := by
  ext1 x
  simp [coin]

theorem coin_law (u : ℝ) :
    MeasurePreserving (coin (chance u)) unitLaw (biasedBit u) := by
  have hm : Measurable (coin (chance u)) := coin_measurable measurable_const measurable_id
  refine ⟨hm, Measure.ext_of_singleton (fun s => ?_)⟩
  have he : (unitLaw.map (coin (chance u))) {true} = biasedBit u {true} := by
    rw [Measure.map_apply hm (measurableSet_singleton true), coin_true,
      unitLaw_pass (chance_valid u), biasedBit_point, sign_true, one_mul, chance]
  cases s
  · have : IsProbabilityMeasure (unitLaw.map (coin (chance u))) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have h : ({false} : Set Bool) = {true}ᶜ := by ext x; cases x <;> simp
    rw [h, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, measure_univ, he]
  · exact he

theorem sampleSigns_law (u : Fin m → ℝ) :
    MeasurePreserving (sampleSigns u) (uniforms m) (biased u) := by
  have hm : Measurable (sampleSigns u) := sampleSigns_measurable measurable_const measurable_id
  refine ⟨hm, Eq.symm (Measure.pi_eq (fun s hs => ?_))⟩
  rw [Measure.map_apply hm (MeasurableSet.pi Set.countable_univ (fun i _ => hs i))]
  change (uniforms m) (Set.pi Set.univ (fun i => coin (chance (u i)) ⁻¹' s i)) = _
  rw [uniforms, Measure.pi_pi]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Measure.map_apply (coin_law (u i)).measurable (hs i), (coin_law (u i)).map_eq]

theorem drawSigns_lintegral (u : Fin m → ℝ) (F : Signs m → ℝ≥0∞) :
    (∫⁻ t, F (drawSigns u t) ∂signLaw m) =
    ENNReal.ofReal (1/2:ℝ) * ((∫⁻ ε, F ε ∂fair m) + (∫⁻ ε, F ε ∂biased u)) := by
  have hm : Measurable (drawSigns u) := drawSigns_measurable measurable_const measurable_id
  have hf : Measurable F := Measurable.of_discrete
  rw [signLaw, lintegral_prod (fun t => F (drawSigns u t)) (hf.comp hm).aemeasurable, lintegral_fintype, Fintype.sum_bool]
  simp only [drawSigns, ite_true, Bool.false_eq_true, ite_false, fairBit_point]
  have ht := ((sampleSigns_law u).comp
    (measurePreserving_snd (μ := fair m))).lintegral_comp hf
  have hs := (measurePreserving_fst (ν := uniforms m) (μ := fair m)).lintegral_comp hf
  simp only [Function.comp_def] at ht
  rw [ht, hs, mul_add]
  ac_rfl

theorem weight_mix (i : ℕ) :
    ENNReal.ofReal (weight i) * ENNReal.ofReal (1/2:ℝ) =
      ENNReal.ofReal (Real.exp 2 * coeff i) := by
  rw [← ENNReal.ofReal_mul (weight_pos _).le, weight]
  congr 1
  ring

end GaussianTilts.Local
