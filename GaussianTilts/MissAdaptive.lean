module

public import GaussianTilts.MissUniform
public import GaussianTilts.Proposition3

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

/-! The reference transcript can be adaptive and have a random stopping time.
Conditioning on its seed leaves a finite deterministic family of directions. -/

variable {d : ℕ} {t h r a δ : ℝ}

def BoundAt (t δ : ℝ) : Prop :=
  ∀ (d n : ℕ) (v : Fin n → Space d), (∀ i, ‖v i‖ = 1) →
    Real.exp (-((n:ℝ)*tail t)) - δ ≤ (gaussian d).real (orthant v t)

def direction (hd : 0 < d) (x : Space d) : Space d :=
  if x = 0 then EuclideanSpace.single ⟨0,hd⟩ (1:ℝ) else unitDir x

theorem direction_norm (hd : 0 < d) (x : Space d) : ‖direction hd x‖ = 1 := by
  by_cases hx : x = 0
  · simp [direction,hx]
  · rw [direction,ite_eq_right hx,norm_unitDir hx]

theorem fixed_miss (P : Sampler d) (hd : 0 < d)
    (hh : 0 < h) (ht : 0 < t) (ha : 0 < a)
    (hr : t*r ≤ h*(√d-a)) (hb : BoundAt t δ) (z : ℝ) :
    Real.exp (-((P.count (zeroOracle d) z : ℝ)*tail t)) - δ - radialError a ≤
      (gaussian d).real (Prod.mk z ⁻¹' (hits P (hiddenCap h r))ᶜ) := by
  let n := P.count (zeroOracle d) z
  let v := fun i : Fin n => direction hd (P.probe (zeroOracle d) z i.val)
  have hs : orthant v t ⊆ (Prod.mk z ⁻¹' (hits P (hiddenCap h r))ᶜ) ∪ badRadius d a := by
    intro g hg
    by_cases hbad : g ∈ badRadius d a
    · exact Or.inr hbad
    have hgood : |‖g‖ - √d| < a := not_le.mp hbad
    left
    rintro ⟨i,hi,hx⟩
    have h₁ := projected_hit hh ht
      (hr.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hgood).1]) hh.le)) hx
    have h₂ := hg ⟨i,hi⟩
    change project (direction hd (P.probe (zeroOracle d) z i)) g ≤ t at h₂
    by_cases hz : P.probe (zeroOracle d) z i = 0
    · rw [hz] at h₁
      simp [unitDir,project] at h₁
      exact (not_lt.mpr ht.le) h₁
    · rw [direction,ite_eq_right hz] at h₂
      exact not_lt.mpr h₂ h₁
  have h := (hb d n v (fun _ => direction_norm hd _)).trans
    ((measureReal_mono hs).trans (measureReal_union_le _ _))
  exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right (radial_tail hd ha) _))

theorem count_integrable (P : Sampler d) (hc : P.cost 1 (zeroOracle d) ≠ ⊤) :
    Integrable (fun z => (P.count (zeroOracle d) z : ℝ)) seedLaw := by
  apply memLp_one_iff_integrable.mp
  apply (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
  simpa only [Policy.cost,ENNReal.ofReal_one] using lt_top_iff_ne_top.mpr hc

theorem count_mean (P : Sampler d) (hc : P.cost 1 (zeroOracle d) ≠ ⊤) :
    (∫ z, (P.count (zeroOracle d) z : ℝ) ∂seedLaw) = (P.cost 1 (zeroOracle d)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (count_integrable P hc).aestronglyMeasurable,P.cost_one _ measurable_const]
  simp

theorem average_miss (P : Sampler d) (hd : 0 < d) (hc : P.cost 1 (zeroOracle d) ≠ ⊤)
    (hh : 0 < h) (ht : 0 < t) (ha : 0 < a)
    (hr : t*r ≤ h*(√d-a)) (hb : BoundAt t δ) :
    Real.exp (-((P.cost 1 (zeroOracle d)).toReal * tail t)) - δ - radialError a ≤
      (seedLaw.prod (gaussian d)).real (hits P (hiddenCap h r))ᶜ := by
  let S := (hits P (hiddenCap h r))ᶜ
  let K := (P.cost 1 (zeroOracle d)).toReal * tail t
  let N := fun z => (P.count (zeroOracle d) z : ℝ)
  let g := fun z => Real.exp (-K) * ((1+K)-N z * tail t) - δ - radialError a
  have hS : MeasurableSet S := (hits_measurable P (hiddenCap_measurable d h r)).compl
  have hN : Integrable N seedLaw := count_integrable P hc
  have hw : Integrable (fun z => (1+K)-N z * tail t) seedLaw :=
    (integrable_const _).sub (hN.mul_const _)
  have hg : Integrable g seedLaw :=
    (((hw.const_mul _).sub (integrable_const _)).sub (integrable_const _))
  have hm : Measurable (fun z => (gaussian d).real (Prod.mk z ⁻¹' S)) :=
    (measurable_measure_prodMk_left (ν := gaussian d) hS).ennreal_toReal
  have hi : Integrable (fun z => (gaussian d).real (Prod.mk z ⁻¹' S)) seedLaw := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have he : (∫ z, g z ∂seedLaw) = Real.exp (-K) - δ - radialError a := by
    have h₁ : Integrable (fun z => Real.exp (-K) * ((1+K)-N z * tail t) - δ) seedLaw :=
      (hw.const_mul _).sub (integrable_const _)
    unfold g
    rw [integral_sub h₁ (integrable_const _),integral_sub (hw.const_mul _) (integrable_const _),
      integral_const_mul,integral_sub (integrable_const _) (hN.mul_const _),integral_mul_const]
    have hy : (∫ z, N z ∂seedLaw) = _ := count_mean P hc
    simp only [integral_const,probReal_univ,one_smul,hy,K,add_sub_cancel_right,mul_one]
  rw [sections _ _ hS,← he]
  refine integral_mono hg hi fun z => ?_
  refine le_trans ?_ (fixed_miss P hd hh ht ha hr hb z)
  exact sub_le_sub (sub_le_sub (exp_tangent K _) le_rfl) le_rfl

end GaussianTilts.Miss
