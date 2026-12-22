module

public import GaussianTilts.OrientationLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation.SignDP

/-! Distribution of the signs and their reported likelihood, including ties. -/

variable {l p : ℕ} {X : Type*} [MeasurableSpace X]

theorem start_meas (m : ℕ) {r : X → Row p} (hr : Measurable r) :
    Measurable (fun x => start m (r x)) :=
  (measurable_const.mul (get_meas p hr)).add_const _

theorem report_meas (p : ℕ) {d : X → Coeff l} {t : X → Tape l}
    (hd : Measurable d) (ht : Measurable t) : Measurable (fun x => report p (d x) (t x)) := by
  have hs := sample_meas l p hd (measurable_const (a := (0:ℝ))) ht
  have hm : Measurable (fun x => table p (d x) 0) :=
    (measurable_pi_apply 0).comp (table_meas p hd)
  have hv := (((hs.snd.div_const (width l)).abs.pow_const p).add_const
    (((width l)^(p/2))⁻¹)).div (start_meas l hm)
  exact hs.fst.prodMk hv

theorem draw_expectation (hp : Even p) (d : Coeff l) (φ : Signs l → ℝ) :
    (∫ t, φ (draw p d t).1 ∂uniforms l) = 𝔼 σ, density p d σ * φ σ := by
  let E := fun σ => {t | (draw p d t).1 = σ}
  have hE (σ : Signs l) : MeasurableSet (E σ) :=
    signs_meas l p d 0 (measurableSet_singleton σ)
  have he : (fun t => φ (draw p d t).1) =
      fun t => ∑ σ : Signs l, (E σ).indicator (fun _ => φ σ) t := by
    funext t
    rw [Finset.sum_eq_single (draw p d t).1, Set.indicator_of_mem
      (show t ∈ E (draw p d t).1 from rfl)]
    · intro σ _ hσ
      exact Set.indicator_of_notMem (show t ∉ E σ from Ne.symm hσ) _
    · simp
  rw [he,integral_finsetSum _ (fun σ _ => (integrable_const _).indicator (hE σ)),
    Fintype.expect_eq_sum_div_card,Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_indicator_const _ (hE σ),smul_eq_mul]
  have hpσ : (uniforms l).real (E σ) = density p d σ / 2^l := draw_probability hp d σ
  rw [hpσ]
  simp only [Signs,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem report_expectation (hp : Even p) (d : Coeff l) (φ : Signs l × ℝ → ℝ) :
    (∫ t, φ (report p d t) ∂uniforms l) =
      𝔼 σ, density p d σ * φ (σ,density p d σ) := by
  simp_rw [report_eq hp]
  exact draw_expectation hp d (fun σ => φ (σ,density p d σ))

theorem density_positive (hp : Even p) (d : Coeff l) (σ : Signs l) :
    0 < density p d σ := div_pos (numerator_pos l hp _) (start_pos l hp d)

theorem density_mean (hp : Even p) (d : Coeff l) :
    (𝔼 σ, density p d σ) = 1 := by
  unfold density
  rw [← Finset.expect_div,← start_average,div_self (start_pos l hp d).ne']

/-- The displayed formula in the appendix, for every positive vector length. -/
theorem density_formula (hp : Even p) (hl : 0 < l) (d : Coeff l) (σ : Signs l) :
    density p d σ =
      (|signSum d σ/(l:ℝ)|^p + ((l:ℝ)^(p/2))⁻¹) /
        ((𝔼 τ, |signSum d τ/(l:ℝ)|^p) + ((l:ℝ)^(p/2))⁻¹) := by
  rw [density,start_average]
  simp only [numerator,width_eq hl,hp.pow_abs,Finset.expect_add_distrib,
    Finset.expect_const, Finset.univ_nonempty]

/-- No signs are drawn in length zero. Our unit-width convention yields
the only vector with probability one, including at exponent zero. -/
theorem empty_density (hp : Even p) (d : Coeff 0) (σ : Signs 0) :
    density p d σ = 1 := by
  rw [density,start_average]
  simp only [signSum,Finset.univ_eq_empty,Finset.sum_empty,Finset.expect_const,
    Finset.univ_nonempty]
  exact div_self (numerator_pos 0 hp 0).ne'

end GaussianTilts.Allocation.SignDP
