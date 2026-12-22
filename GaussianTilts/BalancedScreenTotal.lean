module
public import GaussianTilts.BalancedAngular
public import GaussianTilts.BalancedScreenPrice

@[expose] public section

/-! From conditional sector prices to the actual screening events on the tape. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 90000

theorem psi_nonneg (u : ℝ) : 0 ≤ psi u := by
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro v (rfl|⟨z,_,rfl⟩)
  · exact zero_le_one
  exact measureReal_nonneg

theorem angular_mean (hd : 0 < d) (b : Bool) (n : ℕ) :
    (∫ t : Forward d, anglePrice b n (sector t.2.1) ∂forwardLaw d) = angular b n := by
  let : NeZero (intervals d) := ⟨(intervals_pos hd).ne'⟩
  have hp : MeasurePreserving (fun t : Forward d => t.2.1) (forwardLaw d)
      (fair (Fin (intervals d))) :=
    measurePreserving_fst.comp measurePreserving_snd
  let B := fun j : Fin (intervals d) => anglePrice b n (sector j)
  exact (integral_mp hp (measurable_of_countable B)).trans
    ((fair_expect B).trans (sector_average hd (anglePrice b n)))

theorem sector_price (comp : Comparison) (hd : 0 < d) (hl : Lip 1 f)
    (b : Bool) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16) (t : Forward d) :
    (∫ z, rawAverage 0 (chargedScreen 0 f b n) t z ∂poolLaw d) ≤
      anglePrice b n (sector t.2.1) := by
  let i := sector t.2.1
  have hc := sector_bounds hd t.2.1
  let r := (directionCap n i).toNNReal
  have hr : (r:ℝ) = directionCap n i := Real.coe_toNNReal _ (directionCap_nonneg n i)
  have h : directional n (theta t.2 0) ≤ r := by
    rw [hr]
    exact directionCap_upper hd n t.2.1
  have he := averageScreen_price 0 comp hd hl b hn hn' t hc.1.1 hc.2.1 h
  rw [hr] at he
  exact he

theorem price_proxy (comp : Comparison) (hd : 0 < d) (hl : Lip 1 f)
    (b : Bool) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16) :
    (∫ x, weightAt f x 0 b * proxy f n x ∂sceneLaw d) ≤ angular b n := by
  let := forward_probability hd
  have hf := (lip_one hl).continuous.measurable
  have hi : Integrable (fun x => weightAt f x 0 b * proxy f n x) (sceneLaw d) := by
    refine (weight_int hd hf 0 b).mono'
      ((weightAt_meas hf 0 b).mul (proxy_meas hf n)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hw := (weightAt_pos f x 0 b).le
    have hp : 0 ≤ proxy f n x ∧ proxy f n x ≤ 1 := above_bounds _ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw hp.1)]
    exact mul_le_of_le_one_right hw hp.2
  have hm : Measurable (fun t : Forward d => anglePrice b n (sector t.2.1)) :=
    (measurable_of_countable (fun j : Fin (intervals d) => anglePrice b n (sector j))).comp
      measurable_snd.fst
  have hj := integrable_unit (μ := forwardLaw d) hm (fun _ => ⟨psi_nonneg _,psi_one _⟩)
  rw [scene_to_column hd (W := chargedScreen 0 f b n) hi (screen_section 0 f b n),
    ← angular_mean hd b n]
  refine integral_mono_of_nonneg (Eventually.of_forall ?_) hj
    (Eventually.of_forall (sector_price comp hd hl b hn hn'))
  intro t
  refine integral_nonneg fun z => integral_nonneg fun V => Finset.expect_nonneg fun ε _ => ?_
  exact mul_nonneg (likelihood_pos _ _ _).le (above_bounds _ _).1

theorem weighted_check (comp : Comparison) (hd : 0 < d) (hl : Lip 1 f)
    (b : Bool) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16) :
    weightedTest f 0 b (checkTest f n) ≤ ENNReal.ofReal (angular b n) := by
  have hf := (lip_one hl).continuous.measurable
  have hp (x) : 0 ≤ proxy f n x ∧ proxy f n x ≤ 1 := above_bounds _ _
  refine (weighted_mono f 0 b (checkTest_le f hn hn')).trans ?_
  rw [weighted_ofReal hd hf _ _ (proxy_meas hf n) hp]
  exact ENNReal.ofReal_mono (price_proxy comp hd hl b hn hn')

theorem contrast_excess (rearrange : Ehrhard) (hl : Lip 1 f) :
    (∫ z, above 4.25 (contrastPool f 0 16 z) ∂poolLaw d) ≤ 0.000025 := by
  let G := contrastPool f 0 16
  have hf := (lip_one hl).continuous.measurable
  have hg : Measurable G := contrast_meas hf _ _
  have ht : (∫ u, G (unpack u) ∂stdGaussian (E (poolDim d))) = 0 :=
    (integral_mp (unpack_law (d := d)) hg).trans (contrast_mean hl _ (by decide) le_rfl)
  have hd : (diameter 16:ℝ) ≤ 1.031 := by apply diameter_cert <;> norm_num
  have hs : psi 4.12 ≤ 0.000025 := by
    apply psi_cert (z := 4.119) (y := 0.5884917) (p := 0.000082569267) <;>
      norm_num [RU,RL,polynomial,Finset.sum_range_succ,Nat.factorial]
  have hm : Measurable (fun z => above 4.25 (contrastPool f 0 16 z)) := (above_measurable _).comp hg
  rw [← integral_mp (unpack_law (d := d)) hm]
  refine le_trans (gaussian_excess rearrange (contrast_lip hl 0 (by decide) le_rfl) ?_) hs
  rw [ht]
  linarith

theorem ordinary_high (rearrange : Ehrhard) (hd : 0 < d) (hl : Lip 1 f) :
    (∫⁻ x, highTest f x ∂sceneLaw d) ≤ ENNReal.ofReal 0.000025 := by
  let := forward_probability hd
  let G := fun z => above 4.25 (contrastPool f 0 16 z)
  have hm : Measurable G :=
    (above_measurable _).comp (contrast_meas (lip_one hl).continuous.measurable _ _)
  have hG (x : Scene d) : highTest f x ≤ ENNReal.ofReal (G x.1) := by
    unfold highTest
    split
    next h =>
      have h' := lt_of_lt_of_le h (H_contrast f x.1 0)
      simp only [G,above,ite_eq_left h',ENNReal.ofReal_one,le_refl]
    exact bot_le
  refine (lintegral_mono hG).trans ?_
  have hp : MeasurePreserving Prod.fst (sceneLaw d) (poolLaw d) := measurePreserving_fst
  refine (hp.lintegral_comp hm.ennreal_ofReal).trans_le ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_unit hm (fun _ => above_bounds _ _)) (Eventually.of_forall fun _ =>
      (above_bounds _ _).1)]
  exact ENNReal.ofReal_mono (contrast_excess rearrange hl)

end GaussianTilts.Paper.Balanced.Wrapper
