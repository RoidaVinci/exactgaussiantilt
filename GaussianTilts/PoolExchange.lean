module

public import GaussianTilts.PoolChoice

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Leave

abbrev Group (d : ℕ) := Index → E d
abbrev collection (d : ℕ) := Measure.pi (fun _ : Index => gaussian d)
abbrev Deck (d : ℕ) := Group d × unitInterval
abbrev drawLaw (d : ℕ) := (collection d).prod (volume : Measure unitInterval)
abbrev Route (d : ℕ) := Unit ⊕ E d ⊕ Pool d × ℝ

variable {p : Plan} {d : ℕ} {f : E d → ℝ}

def place (i : Index) (z : Group d) : Pool d := (z i,fun j => z (rest i j))

/-- Each distinguished point yields a fresh 16-anchor pool with the
same distribution. The 17 pools need not be independent. -/
theorem place_preserving (d : ℕ) (i : Index) :
    MeasurePreserving (place (d:=d) i) (collection d) (poolLaw d) := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Index => E d)
  have he : MeasurePreserving e.symm
      ((Measure.pi (fun _ : Fin 16 => gaussian d)).prod (gaussian d)) (collection d) :=
    ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd (fun _ => gaussian d)⟩
  have hm := Measure.measurePreserving_swap.comp
    (he.symm.comp (Allocation.reindex (gaussian d) (Equiv.swap none i)))
  convert hm using 1
  funext z
  apply Prod.ext
  · change z i = z (Equiv.swap none i none)
    rw [Equiv.swap_apply_left]
  · rfl

def values (f : E d → ℝ) (z : Group d) : Values := f ∘ z

theorem values_m (hf : Measurable f) : Measurable (values f) :=
  Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)

theorem height_values (f : E d → ℝ) (z : Group d) (i : Index) :
    height (values f z) i = H f (place i z) := rfl

def route (v : (Group d × Values) × Choice) : Route d :=
  Sum.elim (fun _ => Sum.inl ()) (fun r => Sum.inr
    (Sum.elim (fun i => .inl (v.1.1 i))
      (fun i => .inr (place i v.1.1,height v.1.2 i)) r)) v.2

theorem route_m (d : ℕ) : Measurable (route (d:=d)) := by
  apply measurable_from_prod_countable_left
  rintro (_|i|i)
  · exact measurable_const
  · exact measurable_inr.comp (measurable_inl.comp ((measurable_pi_apply i).comp measurable_fst))
  · exact measurable_inr.comp (measurable_inr.comp
      (((place_preserving d i).measurable.comp measurable_fst).prodMk
        ((height_m i).comp measurable_snd)))

def choose (hp : p.Valid) (v : Deck d × Values) :=
  route ((v.1.1,v.2),draw hp v.2 v.1.2)

theorem choose_m (hp : p.Valid) (d : ℕ) : Measurable (choose (d:=d) hp) :=
  (route_m d).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
    ((draw_m hp).comp (measurable_snd.prodMk measurable_fst.snd)))

def selected (hp : p.Valid) (f : E d → ℝ) (v : Deck d) :=
  choose hp (v,values f v.1)

theorem selected_m (hp : p.Valid) (hf : Measurable f) : Measurable (selected hp f) :=
  (choose_m hp d).comp (measurable_id.prodMk ((values_m hf).comp measurable_fst))

def test (ψ : E d → ℝ≥0∞) (φ : Pool d × ℝ → ℝ≥0∞) : Route d → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (Sum.elim ψ φ)

theorem test_m {ψ : E d → ℝ≥0∞} {φ : Pool d × ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) (hφ : Measurable φ) : Measurable (test ψ φ) :=
  measurable_const.sumElim (hψ.sumElim hφ)

def low (f : E d → ℝ) (z : Pool d) := min (exp (H f z)) limit

def score (p : Plan) (f : E d → ℝ) (ψ : E d → ℝ≥0∞) (φ : Pool d × ℝ → ℝ≥0∞)
    (z : Pool d) :=
  ENNReal.ofReal (low f z) * ψ z.1 +
    ENNReal.ofReal (if high f z then 4.65*p.total else 0) * φ (z,H f z)

theorem low_m (hf : Measurable f) : Measurable (low f) :=
  (H_meas hf).exp.min measurable_const

theorem score_m (p : Plan) (hf : Measurable f)
    {ψ : E d → ℝ≥0∞} {φ : Pool d × ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) (hφ : Measurable φ) :
    Measurable (score p f ψ φ) :=
  ((low_m hf).ennreal_ofReal.mul (hψ.comp measurable_fst)).add
    ((Measurable.ite (high_meas hf) measurable_const measurable_const).ennreal_ofReal.mul
      (hφ.comp (measurable_id.prodMk (H_meas hf))))

theorem draw_score (hp : p.Valid) (f : E d → ℝ) (z : Group d)
    (ψ : E d → ℝ≥0∞) (φ : Pool d × ℝ → ℝ≥0∞) :
    ENNReal.ofReal (width p) * (∫⁻ u, test ψ φ (selected hp f (z,u))) =
      ∑ i, score p f ψ φ (place i z) := by
  have he : (∑ i, score p f ψ φ (place i z)) =
      (∑ i, ENNReal.ofReal (direct (values f z) i)*ψ (z i)) +
      (∑ i, ENNReal.ofReal (plain p (values f z) i)*φ (place i z,height (values f z) i)) := by
    rw [← Finset.sum_add_distrib]
    rfl
  rw [he]
  exact draw_law hp (values f z)
    (fun k => test ψ φ (route ((z,values f z),k))) rfl

theorem deck_score (hp : p.Valid) (hf : Measurable f)
    {ψ : E d → ℝ≥0∞} {φ : Pool d × ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) (hφ : Measurable φ) :
    ENNReal.ofReal (width p/17) *
      (∫⁻ v, test ψ φ (selected hp f v) ∂drawLaw d) =
    ∫⁻ z, score p f ψ φ z ∂poolLaw d := by
  have hm : Measurable (fun v => test ψ φ (selected hp f v)) :=
    (test_m hψ hφ).comp (selected_m hp hf)
  rw [drawLaw,lintegral_prod _ hm.aemeasurable,div_eq_inv_mul,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ (17:ℝ)⁻¹),mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal (width p)) _ ENNReal.ofReal_ne_top]
  simp_rw [draw_score hp f _ ψ φ]
  have h (i : Index) : Measurable (fun z => score p f ψ φ (place i z)) :=
    (score_m p hf hψ hφ).comp (place_preserving d i).measurable
  rw [lintegral_finsetSum _ (fun i _ => h i)]
  have he (i : Index) :
      (∫⁻ z, score p f ψ φ (place i z) ∂collection d) =
        ∫⁻ z, score p f ψ φ z ∂poolLaw d :=
    (place_preserving d i).lintegral_comp (score_m p hf hψ hφ)
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : Fintype.card Index = 17 := by simp [Index]
  rw [hc,ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  norm_num
  exact ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)

end Leave

end GaussianTilts.Paper.Balanced.Wrapper
