module
public import GaussianTilts.BalancedReindex

@[expose] public section

/-! A marked likelihood can charge any rare event, including a test randomized by a different tape. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option maxHeartbeats 600000

theorem mark_excess (rearrange : Ehrhard) (hd : 0 < d) (hl : Lip 1 f)
    (i : ℕ) (b : Bool) {c : ℝ} (hc : 0 ≤ c) (ε : Pattern i) :
    (∫ x, max (weightAt f x i b - c) 0 ∂sceneLaw d) ≤
      ∫ y, max (likelihood ε (tilt i b) y - c) 0 ∂stdGaussian (E (size fast i)) := by
  let := forward_probability hd
  have hf := lip_one hl
  have hi := ((weight_int hd hf.continuous.measurable i b).sub'
    (integrable_const c)).pos_part
  let W := fun (t : Forward d) (z : Pool d) (V : panel d i) (δ : Pattern i) =>
    max (likelihood δ (tilt i b) (raw f t.2 i z.1 V) - c) 0
  refine raw_const_le hd (i := i) (W := W) hi
    (fun t z V w δ => ?_) (fun _ _ _ _ => le_max_right _ _) ?_
  · rw [restored_weight]
  intro t z
  let A := probe fast f i (precenter t.2 i z.1)
  have hA : LipschitzWith 1 A := probe_lip hd hf _ _ _
  exact convex_comparison rearrange (halfCount_pos _ _) ε
    (A := fun p : E d × E d => A p.2) (hA.continuous.measurable.comp measurable_snd)
    (fun _ => hA) 0 (tilt_nonneg i b) hc

theorem weighted_rare_real (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) (i : ℕ) (b : Bool) {F : Scene d → ℝ}
    (hF : Measurable F) (hb : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    {g : ℝ} (h : (∫ x, F x ∂sceneLaw d) ≤ survival g) :
    (∫ x, weightAt f x i b * F x ∂sceneLaw d) ≤
      psi (g - drift (halfCount fast i) (tilt i b)) := by
  let := forward_probability hd
  have hn := halfCount_pos fast i
  obtain ⟨ε⟩ := (inferInstance : Nonempty (Pattern i))
  obtain ⟨p⟩ := profile_exists rearrange contract hn ε (tilt i b)
  obtain ⟨c,hc,he⟩ := p.attained hn monotone_id g
  change c * (∫ z, above g z ∂seedLaw) + (∫ z, max (p.w z - c) 0 ∂seedLaw) =
    ∫ z, above g (p.T z) ∂seedLaw at he
  rw [integral_above,p.integral_law hn (f := fun x => max (x-c) 0) (by fun_prop)] at he
  have hi := (integrable_unit (μ := sceneLaw d) hF hb).const_mul c
  have hj := ((weight_int hd (lip_one hl).continuous.measurable i b).sub'
    (integrable_const c)).pos_part
  have ha := mark_excess rearrange hd hl i b hc ε
  refine le_trans ?_ (shift_tail ls p hn (tilt_nonneg i b) g)
  rw [← he]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h hc) ha)
  rw [← integral_const_mul,← integral_add hi hj]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    mul_nonneg (weightAt_pos f x i b).le (hb x).1) (hi.add hj)
    (Filter.Eventually.of_forall fun x => test_price (hb x))

theorem weighted_ofReal (hd : 0 < d) (hf : Measurable f)
    (i : ℕ) (b : Bool) {F : Scene d → ℝ} (hF : Measurable F)
    {C : ℝ} (hb : ∀ x, 0 ≤ F x ∧ F x ≤ C) :
    weightedTest f i b (fun x => ENNReal.ofReal (F x)) =
      ENNReal.ofReal (∫ x, weightAt f x i b * F x ∂sceneLaw d) := by
  have hi : Integrable (fun x => weightAt f x i b * F x) (sceneLaw d) := by
    refine ((weight_int hd hf i b).mul_const C).mono'
      ((weightAt_meas hf i b).mul hF).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hw := (weightAt_pos f x i b).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (hb x).1)]
    exact mul_le_mul_of_nonneg_left (hb x).2 hw
  unfold weightedTest
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x =>
    mul_nonneg (weightAt_pos f x i b).le (hb x).1)]
  exact lintegral_congr fun x => (ENNReal.ofReal_mul (weightAt_pos f x i b).le).symm

theorem weighted_rare (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) (i : ℕ) (b : Bool) {F : Scene d → ℝ≥0∞}
    (hF : Measurable F) (hb : ∀ x, F x ≤ 1)
    {g : ℝ} (h : (∫⁻ x, F x ∂sceneLaw d) ≤ ENNReal.ofReal (survival g)) :
    weightedTest f i b F ≤ ENNReal.ofReal (psi (g - drift (halfCount fast i) (tilt i b))) := by
  let := forward_probability hd
  have hn (x) := (lt_of_le_of_lt (hb x) ENNReal.one_lt_top).ne
  have hr (x) : 0 ≤ (F x).toReal ∧ (F x).toReal ≤ 1 := ⟨ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hb x)⟩
  have hg : (∫ x, (F x).toReal ∂sceneLaw d) ≤ survival g := by
    rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ survival g from measureReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal (integrable_unit hF.ennreal_toReal hr)
        (Eventually.of_forall fun x => (hr x).1)]
    simpa only [ENNReal.ofReal_toReal (hn _)] using! h
  have hw := weighted_ofReal hd (lip_one hl).continuous.measurable i b hF.ennreal_toReal hr
  simp only [ENNReal.ofReal_toReal (hn _)] at hw
  rw [hw]
  exact ENNReal.ofReal_le_ofReal
    (weighted_rare_real rearrange contract ls hd hl i b hF.ennreal_toReal hr hg)

end GaussianTilts.Paper.Balanced.Wrapper
