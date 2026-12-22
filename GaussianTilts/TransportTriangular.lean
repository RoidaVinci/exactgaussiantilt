module

public import GaussianTilts.TransportMarginal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! The triangular transport is constructed by induction on dimension. Both the
output law and the comparison of interpolated laws hold for all measurable
oscillations, with no differentiability assumption on the potential. -/

section Push

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {v : E → ℝ}
  {T : E → E} {F : E → ℝ≥0∞}

theorem push_integral (hT : Measurable T) (hv : Measurable v)
    (h : μ.map T = reweight μ v) (hF : Measurable F) :
    (∫⁻ z, F (T z) ∂μ) = ∫⁻ z, density (v z) * F z ∂μ := by
  rw [← lintegral_map hF hT, h, reweight, lintegral_withDensity_eq_lintegral_mul _
    (density_measurable.comp hv) hF]
  rfl

theorem push_of_integral (hT : Measurable T) (hv : Measurable v)
    (h : ∀ F : E → ℝ≥0∞, Measurable F →
      (∫⁻ z, F (T z) ∂μ) = ∫⁻ z, density (v z) * F z ∂μ) :
    μ.map T = reweight μ v := by
  ext s hs
  have hm : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, lintegral_map hm hT, h _ hm,
    ← lintegral_indicator_one (μ := reweight μ v) hs, reweight,
    lintegral_withDensity_eq_lintegral_mul _ (density_measurable.comp hv) hm]
  rfl

end Push

variable {d : ℕ} {L : ℝ} {u : Space (d+1) → ℝ} {S : Space d → Space d}

def liftMap (u : Space (d+1) → ℝ) (S : Space d → Space d) (z : Space (d+1)) :=
  join (S (rest z)) (quantileMap (conditional u (S (rest z))) (z 0))

@[simp] theorem liftMap_join (u : Space (d+1) → ℝ) (S : Space d → Space d)
    (x : Space d) (a : ℝ) :
    liftMap u S (join x a) = join (S x) (quantileMap (conditional u (S x)) a) := by
  simp [liftMap]

private theorem combine_measurable (hs : Measurable S) (Q : Space d → ℝ → ℝ)
    (hQ : Measurable (Function.uncurry Q)) :
    Measurable (fun z : Space (d+1) => join (S (rest z)) (Q (S (rest z)) (z 0))) := by
  have h₁ : Measurable (fun z : Space (d+1) => S (rest z)) := hs.comp rest_continuous.measurable
  have h₂ := (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) 0).measurable
  have h₃ : Measurable (fun z : Space (d+1) => Q (S (rest z)) (z 0)) :=
    hQ.comp (h₁.prodMk h₂)
  exact join_measurable h₁ h₃

theorem liftMap_measurable (hu : Measurable u) (hl : Oscillation L u) (hs : Measurable S) :
    Measurable (liftMap u S) :=
  combine_measurable hs (fun x a => quantileMap (conditional u x) a)
    (quantileMap_joint (conditional_measurable hu) (conditional_normalized hu hl))
theorem liftMap_push (hu : Measurable u) (hl : Oscillation L u) (hs : Measurable S)
    (hpush : (gaussian d).map S = reweight (gaussian d) (marginal u)) :
    (gaussian (d+1)).map (liftMap u S) = reweight (gaussian (d+1)) u := by
  have hT := liftMap_measurable hu hl hs
  refine push_of_integral hT hu ?_
  intro F hF
  let G := fun x => ∫⁻ a, density (conditional u x a) * F (join x a) ∂seedLaw
  have hG : Measurable G := Measurable.lintegral_prod_right'
    ((density_measurable.comp (conditional_measurable hu)).mul (hF.comp join_continuous.measurable))
  have h₁ : Measurable (fun z => F (liftMap u S z)) := hF.comp hT
  have h₂ : Measurable (fun z => density (u z) * F z) := (density_measurable.comp hu).mul hF
  rw [lintegral_join h₁, lintegral_join h₂]
  calc
    _ = ∫⁻ x, G (S x) ∂gaussian d := by
      apply lintegral_congr
      intro x
      simp only [liftMap_join]
      have hn := conditional_normalized hu hl (S x)
      exact push_integral (quantileMap_strict hn).monotone.measurable hn.measurable
        (quantileMap_push hn) (F := fun a => F (join (S x) a))
        (hF.comp (join_measurable measurable_const measurable_id))
    _ = ∫⁻ x, density (marginal u x) * G x ∂gaussian d :=
      push_integral hs (marginal_measurable hu) hpush hG
    _ = _ := by
      apply lintegral_congr
      intro x
      simp only [G, ← lintegral_const_mul' _ _ (density_finite _)]
      apply lintegral_congr
      intro a
      rw [decompose u x a, density_add, mul_assoc]

theorem liftMap_displacement (hu : Measurable u) (hl : Oscillation L u) (hs : Measurable S)
    (hD : Displacement (gaussian d) (marginal u) S) :
    Displacement (gaussian (d+1)) u (liftMap u S) := by
  have hT := liftMap_measurable hu hl hs
  intro t ht F hF
  let G := fun x => ∫⁻ a, F (join x a) ∂seedLaw
  have hG : Measurable G := Measurable.lintegral_prod_right' (hF.comp join_continuous.measurable)
  have h₁ : Measurable (fun z => F (interpolate z (liftMap u S z) t) *
      correction t (u (liftMap u S z)) z (liftMap u S z)) := by
    unfold correction interpolate
    fun_prop
  rw [lintegral_join h₁, lintegral_join hF]
  refine le_trans ?_ (hD t ht G hG)
  apply lintegral_mono
  intro x
  let y := S x
  let z := interpolate x y t
  let H := fun a => F (join z a)
  have hH : Measurable H := hF.comp (join_measurable measurable_const measurable_id)
  have hline := scalar_displacement (conditional_normalized hu hl y) t ht H hH
  let c := correction t (marginal u y) x y
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  refine le_trans ?_ (mul_le_mul_left hline c)
  rw [← lintegral_mul_const' _ _ hc]
  apply lintegral_mono
  intro a
  simp only [liftMap_join, join_interpolate, decompose u (S x)
    (quantileMap (conditional u (S x)) a), join_correction]
  exact le_of_eq (by unfold H z y c; ac_rfl)

theorem zero_normalized {u : Space 0 → ℝ} (hu : Normalized (gaussian 0) u) (x : Space 0) :
    u x = 0 := by
  have he : (fun y => density (u y)) = (fun _ => density (u x)) := by
    funext y
    rw [Subsingleton.elim y x]
  have h := hu.mass
  rw [he, lintegral_const, measure_univ, mul_one, density, ENNReal.ofReal_eq_one,
    Real.exp_eq_one_iff] at h
  exact h

/-- A single triangular map realizes the tilt and simultaneously controls all
interpolated pushforwards. -/
theorem exists_triangular {d : ℕ} {u : Space d → ℝ}
    (hu : Normalized (gaussian d) u) (hl : Oscillation L u) :
    ∃ T : Space d → Space d, Measurable T ∧
      (gaussian d).map T = reweight (gaussian d) u ∧ Displacement (gaussian d) u T := by
  induction d with
  | zero =>
    refine ⟨id, measurable_id, ?_, ?_⟩
    · apply push_of_integral measurable_id hu.measurable
      intro F _
      simp [zero_normalized hu]
    · intro t ht F _
      apply lintegral_mono
      intro x
      simp only [id_eq, correction, zero_normalized hu, sub_self, norm_zero]
      rw [show interpolate x x t = x by unfold interpolate; module]
      simp
  | succ d ih =>
    obtain ⟨S,hs,hpush,hD⟩ := ih (marginal_normalized hu hl)
      (marginal_oscillation hu.measurable hl)
    exact ⟨liftMap u S, liftMap_measurable hu.measurable hl hs,
      liftMap_push hu.measurable hl hs hpush, liftMap_displacement hu.measurable hl hs hD⟩

end GaussianTilts.Transport
