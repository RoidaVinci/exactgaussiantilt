module
public import GaussianTilts.BalancedScreenGap
public import GaussianTilts.BalancedDirect

@[expose] public section

/-! The cost of passing a partial screen under a likelihood mark is priced by the joint, direction-sensitive comparison. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
open scoped NNReal
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 90000

def proxy (f : E d → ℝ) (n : ℕ) (x : Scene d) :=
  above (height n) (contrastPool f x.2.1 n x.1)

theorem proxy_meas (hf : Measurable f) (n : ℕ) : Measurable (proxy f n) :=
  (above_measurable _).comp (switch (j := fun x : Scene d => x.2.1)
    (F := fun a x => contrastPool f a n x.1) measurable_snd.fst
    (fun a => (contrast_meas hf a n).comp measurable_fst))

def checkTest (f : E d → ℝ) (n : ℕ) (x : Scene d) : ℝ≥0∞ := if examine f x n then 1 else 0

theorem checkTest_meas (hf : Measurable f) (n : ℕ) : Measurable (checkTest f n) :=
  Measurable.ite (examine_meas hf n) measurable_const measurable_const

theorem checkTest_le (f : E d → ℝ) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16)
    (x : Scene d) : checkTest f n x ≤ ENNReal.ofReal (proxy f n x) := by
  unfold checkTest
  split
  next h => simp only [proxy,above,ite_eq_left (screen_gap f x hn hn' h),ENNReal.ofReal_one,
    le_refl]
  exact bot_le

theorem checkTest_last (f : E d → ℝ) : checkTest f 16 = highTest f := by
  ext x
  simp only [checkTest,highTest,examine_last]

def chargedScreen (i : ℕ) (f : E d → ℝ) (b : Bool) (n : ℕ) (t : Forward d) (z : Pool d)
    (V : panel d i) (ε : Pattern i) :=
  likelihood ε (tilt i b) (raw f t.2 i z.1 V) *
    above (height n) (contrastPool f t.1 n
      (place t.1 (theta t.2 i) z (velocity ε V)))

theorem screen_section (i : ℕ) (f : E d → ℝ) (b : Bool) (n : ℕ) (t : Forward d)
    (z : Pool d) (V : panel d i) (w : E d) (ε : Pattern i) :
    weightAt f (restored t i ε (z,V,w)) i b * proxy f n (restored t i ε (z,V,w)) =
      chargedScreen i f b n t z V ε := by
  rw [restored_weight]
  rfl

theorem chargedScreen_meas (i : ℕ) (hf : Measurable f) (b : Bool) (n : ℕ)
    (t : Forward d) (ε : Pattern i) :
    Measurable (fun p : Pool d × panel d i => chargedScreen i f b n t p.1 p.2 ε) := by
  have ha : Measurable (fun p : Pool d × panel d i => (t,p.1,p.2,(0:E d))) :=
    measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hm := (raw_meas hf i).comp ha
  have hw : Measurable (fun p : Pool d × panel d i => (p.1,velocity ε p.2)) :=
    measurable_fst.prodMk ((velocity_law (d := d) (halfCount_pos fast i) ε).measurable.comp measurable_snd)
  have hr := ((likelihood_lip (halfCount_pos fast i) ε (tilt i b)).continuous.measurable.comp hm).mul
    ((above_measurable (height n)).comp ((contrast_meas hf t.1 n).comp
      ((place_meas (d := d) t.1 (theta t.2 i)).comp hw)))
  exact hr

theorem chargedScreen_int (i : ℕ) (hf : Measurable f) (b : Bool) (n : ℕ)
    (t : Forward d) (z : Pool d) (ε : Pattern i) :
    Integrable (fun V => chargedScreen i f b n t z V ε) (stdGaussian (panel d i)) := by
  have hz : Measurable (fun V : panel d i => (z,V)) := measurable_const.prodMk measurable_id
  have hm := (chargedScreen_meas i hf b n t ε).comp hz
  refine (integrable_const (count (halfCount fast i))).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun V => ?_)
  have h₀ := likelihood_pos ε (tilt i b) (raw f t.2 i z.1 V)
  have h₁ := above_bounds (height n) (contrastPool f t.1 n (place t.1 (theta t.2 i) z (velocity ε V)))
  have hs : 0 ≤ chargedScreen i f b n t z V ε := mul_nonneg h₀.le h₁.1
  rw [Real.norm_eq_abs,abs_of_nonneg hs]
  exact (mul_le_of_le_one_right h₀.le h₁.2).trans (likelihood_le _ _ _)

theorem averageScreen_meas (i : ℕ) (hf : Measurable f) (b : Bool) (n : ℕ) (t : Forward d) :
    Measurable (rawAverage i (chargedScreen i f b n) t) := by
  have hm : Measurable (fun p : Pool d × panel d i =>
      𝔼 ε, chargedScreen i f b n t p.1 p.2 ε) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (Finset.measurable_sum _ fun ε _ => chargedScreen_meas i hf b n t ε).div_const _
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

def screenResponse (i : ℕ) (f : E d → ℝ) (t : Forward d) (p : E (poolDim d) × E d) :=
  probe fast f i (precenter t.2 i (unpack p.1).1) p.2

theorem screenResponse_meas (i : ℕ) (hf : Measurable f) (t : Forward d) :
    Measurable (screenResponse i f t) := by
  have hu : Measurable (fun p : E (poolDim d) × E d => (unpack p.1).1) :=
    ((unpack_law (d := d)).measurable.comp measurable_fst).fst
  have hp : Measurable (fun p : E (poolDim d) × E d =>
      precenter t.2 i (unpack p.1).1) :=
    ((measurable_const (a := cos (width d i))).smul hu).add (measurable_const (a := (path t.2 i).2))
  exact (hf.comp (hp.add ((measurable_const (a := Arc.scale fast d i)).smul measurable_snd))).div_const _

theorem averageScreen_eq (i : ℕ) (hf : Measurable f) (b : Bool) (n : ℕ) (t : Forward d) :
    (∫ z, rawAverage i (chargedScreen i f b n) t z ∂poolLaw d) =
      biased (screenResponse i f t) (tilt i b)
        (exceed (halfCount fast i) (displaced f t.1 (theta t.2 i) n) (height n)) := by
  rw [← integral_mp (unpack_law (d := d)) (averageScreen_meas i hf b n t)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  exact integral_expect (chargedScreen_int i hf b n t (unpack u))

theorem averageScreen_price (i : ℕ) (comp : Comparison) (hd : 0 < d) (hl : Lip 1 f)
    (b : Bool) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16) (t : Forward d)
    (hc : 0 ≤ cos (theta t.2 i)) (hs : 0 ≤ sin (theta t.2 i))
    {r : ℝ≥0} (hr : directional n (theta t.2 i) ≤ r) :
    (∫ z, rawAverage i (chargedScreen i f b n) t z ∂poolLaw d) ≤
      psi ((height n - r*drift (halfCount fast i) (tilt i b)) / diameter n) := by
  have hf := (lip_one hl).continuous.measurable
  rw [averageScreen_eq i hf]
  have hL (u) : LipschitzWith 1 (fun w => screenResponse i f t (u,w)) :=
    probe_lip hd (lip_one hl) fast i (precenter t.2 i (unpack u).1)
  have h := (comp d (poolDim d) (halfCount fast i) (halfCount_pos fast i) (screenResponse i f t)
    (screenResponse_meas i hf t) hL (tilt i b) (tilt_nonneg i b)).1 (displaced f t.1 (theta t.2 i) n) (diameter n) r (diameter_pos n)
      (displaced_joint hl t.1 (theta t.2 i) hn hn')
      (displaced_direction hl t.1 hc hs hn' hr) (height n)
  dsimp only at h
  rw [displaced_mean hl t.1 (theta t.2 i) hn hn',sub_zero] at h
  exact h

end GaussianTilts.Paper.Balanced.Wrapper
