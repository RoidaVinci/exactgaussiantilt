module

public import GaussianTilts.HardCompress
public import GaussianTilts.HardAlgorithm
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {m n d : ℕ}

/-- Argument p is the squared radius. The set is empty for p ≤ 0. -/
def region (d : ℕ) (p : ℝ) := {v : E d | ‖v‖^2 < p}

theorem region_eq (d : ℕ) (p : ℝ) : region d p = ball 0 (√p) := by
  ext v
  rw [mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg v)]
  rfl

theorem region_m (d : ℕ) (p : ℝ) : MeasurableSet (region d p) :=
  measurableSet_lt (measurable_id.norm.pow_const 2) measurable_const

theorem region_fin (d : ℕ) (p : ℝ) : volume (region d p) ≠ ⊤ := by
  rw [region_eq]
  exact measure_ball_ne_top

def unitVol (d : ℕ) := volume.real (ball (0 : E d) 1)

theorem unitVol_pos (d : ℕ) : 0 < unitVol d :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : E d) zero_lt_one).ne' measure_ball_ne_top

theorem vol_pos {p : ℝ} (hp : 0 < p) (hd : d = 2*m) :
    volume.real (region d p) = unitVol d * p^m := by
  rw [region_eq,measureReal_def,Measure.addHaar_ball_of_pos _ _ (Real.sqrt_pos.mpr hp),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace,
    Fintype.card_fin,hd,pow_mul,Real.sq_sqrt hp.le,mul_comm]
  rfl

theorem vol_all (hm : 0 < m) (p : ℝ) :
    volume.real (region (2*m) p) = unitVol (2*m) * max p 0 ^ m := by
  by_cases hp : 0 < p
  · rw [max_eq_left hp.le,vol_pos hp rfl]
  have he : region (2*m) p = ∅ := eq_empty_of_forall_notMem fun v hv =>
    hp ((sq_nonneg ‖v‖).trans_lt hv)
  simp [he,max_eq_right (le_of_not_gt hp),zero_pow hm.ne']

theorem radial_section (hm : 0 < m) (p a : ℝ) (c : ℝ≥0∞) :
    (∫⁻ v : E (2*m), c * (Iio p).indicator (1 : ℝ → ℝ≥0∞) (a+‖v‖^2)) =
      c * ENNReal.ofReal (unitVol (2*m) * max (p-a) 0 ^ m) := by
  have hi : (fun v : E (2*m) => (Iio p).indicator (1 : ℝ → ℝ≥0∞) (a+‖v‖^2)) =
      (region (2*m) (p-a)).indicator 1 := by
    funext v
    simp only [indicator,Iio,region,mem_ofPred_eq,Pi.one_apply,lt_sub_iff_add_lt']
  rw [show (fun v : E (2*m) => c * (Iio p).indicator (1 : ℝ → ℝ≥0∞) (a+‖v‖^2)) =
    fun v => c * (region (2*m) (p-a)).indicator 1 v from
    funext fun v => congrArg (c * ·) (congrFun hi v)]
  have h : Measurable ((region (2*m) (p-a)).indicator (1 : E (2*m) → ℝ≥0∞)) :=
    measurable_const.indicator (region_m _ _)
  rw [lintegral_const_mul _ h,lintegral_indicator_one (region_m _ _),
    ← vol_all hm, ofReal_measureReal (region_fin _ _)]

def rad (b : E n → ℝ) (k : ℕ) (p : ℝ) :=
  ∫ u, b u * max (p-‖u‖^2) 0 ^ k

def ballMass (z : E d → ℝ) (p : ℝ) := ∫ v in region d p, z v

def UnitWeight (b : E n → ℝ) :=
  Measurable b ∧ ∀ u, b u ∈ Icc (0:ℝ) 1

def Weight (b : E n → ℝ≥0∞) :=
  Measurable b ∧ ∀ u, b u ≤ 1

def realPart (b : E n → ℝ≥0∞) (u : E n) := (b u).toReal

theorem Weight.realPart_w {b : E n → ℝ≥0∞} (hb : Weight b) : UnitWeight (realPart b) :=
  ⟨hb.1.ennreal_toReal,fun u => ⟨ENNReal.toReal_nonneg,by
    simpa only [realPart,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hb.2 u)⟩⟩

theorem radial_real (hm : 0 < m) {b : E n → ℝ≥0∞} (hb : Weight b) (p : ℝ) :
    (∫⁻ u, ∫⁻ v : E (2*m), b u *
      (Iio p).indicator (1 : ℝ → ℝ≥0∞) (‖u‖^2 + ‖v‖^2)).toReal =
      unitVol (2*m) * rad (realPart b) m p := by
  simp_rw [radial_section hm]
  have hn := (unitVol_pos (2*m)).le
  have hmeas : Measurable (fun u => b u *
      ENNReal.ofReal (unitVol (2*m) * max (p-‖u‖^2) 0 ^ m)) := by
    have hb' := hb.1
    fun_prop
  rw [← integral_toReal hmeas.aemeasurable,rad, ← integral_const_mul]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (mul_nonneg hn (pow_nonneg (le_max_right _ _) _)),realPart]
    ring
  · refine Eventually.of_forall fun u => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact (hb.2 u).trans_lt ENNReal.one_lt_top

theorem ball_real {z : E d → ℝ≥0∞} (hz : Weight z) (p : ℝ) :
    (∫⁻ v, z v * (Iio p).indicator (1 : ℝ → ℝ≥0∞) (‖v‖^2)).toReal =
      ballMass (realPart z) p := by
  have he : (fun v => z v * (Iio p).indicator (1 : ℝ → ℝ≥0∞) (‖v‖^2)) =
      (region d p).indicator z := by
    funext v
    by_cases hv : ‖v‖^2 < p <;> simp [region,hv]
  rw [he,lintegral_indicator (region_m _ _),ballMass]
  exact (integral_toReal hz.1.aemeasurable
    (Eventually.of_forall fun x => (hz.2 x).trans_lt ENNReal.one_lt_top)).symm

end GaussianTilts.Paper.Hard
