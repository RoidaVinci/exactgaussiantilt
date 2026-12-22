module

public import GaussianTilts.AllocTrialLaw
public import GaussianTilts.AllocRestartCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! Query moments. All estimates hold for extended nonnegative quantities,
so proving finiteness of the bound suffices. -/

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {a : Measure A} {b : Measure B} {r : ℝ}

def queryMoment (a : Measure A) (c : A → ℕ) (r : ℝ) :=
  ∫⁻ t, (c t : ℝ≥0∞) ^ r ∂a

theorem queryCost_moment (a : Measure A) (c : A → ℕ) (_hr : 0 < r) :
    queryCost a c r = (queryMoment a c r) ^ (1 / r) := rfl

theorem queryCost_pow (a : Measure A) (c : A → ℕ) (hr : 0 < r) :
    queryCost a c r ^ r = queryMoment a c r := by
  rw [queryCost_moment a c hr, one_div, ENNReal.rpow_inv_rpow hr.ne']

theorem queryCost_comp {f : A → B} (hf : MeasurePreserving f a b)
    {c : B → ℕ} (hc : Measurable c) (r : ℝ) :
    queryCost a (c ∘ f) r = queryCost b c r := by
  have hm : Measurable fun t => (c t : ℝ≥0∞)^r :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp hc
  rw [queryCost,queryCost,← hf.map_eq, lintegral_map hm hf.measurable]
  rfl

theorem queryCost_mono (a : Measure A) {c d : A → ℕ} (h : ∀ t, c t ≤ d t) (r : ℝ) :
    queryCost a c r ≤ queryCost a d r := by
  unfold queryCost
  rcases le_total 0 r with hr | hr
  · exact ENNReal.rpow_le_rpow (lintegral_mono fun t =>
      ENNReal.rpow_le_rpow (Nat.cast_le.mpr (h t)) hr) (by positivity)
  · have anti {x y : ℝ≥0∞} {q : ℝ} (h : x ≤ y) (hq : q ≤ 0) : y^q ≤ x^q := by
      rw [← neg_neg q, ENNReal.rpow_neg y (-q), ENNReal.rpow_neg x (-q)]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h (neg_nonneg.mpr hq))
    exact anti (lintegral_mono fun t => anti (Nat.cast_le.mpr (h t)) hr)
      (div_nonpos_of_nonneg_of_nonpos zero_le_one hr)

theorem queryCost_const (a : Measure A) [IsProbabilityMeasure a] (n : ℕ) (hr : 0 < r) :
    queryCost a (fun _ => n) r = n := by
  simp [queryCost,one_div,ENNReal.rpow_rpow_inv hr.ne']

theorem queryCost_add (a : Measure A) {c d : A → ℕ}
    (hc : Measurable c) (hd : Measurable d) (hr : 1 ≤ r) :
    queryCost a (fun t => c t + d t) r ≤ queryCost a c r + queryCost a d r := by
  have hr' := zero_lt_one.trans_le hr
  rw [queryCost_eq a (c := fun t => c t + d t) (hc.add hd) hr', queryCost_eq a hc hr', queryCost_eq a hd hr']
  simpa only [Nat.cast_add,Pi.add_def] using
    eLpNorm_add_le (μ := a) (f := fun t => (c t : ℝ)) (g := fun t => (d t : ℝ))
      ((ENNReal.ofReal_one.symm).trans_le (ENNReal.ofReal_mono hr))

theorem queryCost_sum (a : Measure A) {ι : Type*} [Fintype ι] {c : ι → A → ℕ}
    (hc : ∀ i, Measurable (c i)) (hr : 1 ≤ r) :
    queryCost a (fun t => ∑ i, c i t) r ≤ ∑ i, queryCost a (c i) r := by
  have hr' := zero_lt_one.trans_le hr
  have hm : Measurable (fun t => ∑ i, c i t) :=
    Finset.measurable_sum _ (fun i _ => hc i)
  rw [queryCost_eq a hm hr']
  simp_rw [fun i => queryCost_eq a (hc i) hr']
  simpa only [Nat.cast_sum,Finset.sum_fn] using
    eLpNorm_sum_le (μ := a) (s := Finset.univ) (f := fun i t => (c i t : ℝ))
      ((ENNReal.ofReal_one.symm).trans_le (ENNReal.ofReal_mono hr))

variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R}

namespace Operations
variable (M : Operations Z F R)

def forwardCost (μ : Measure F) (r : ℝ) (z : Z) := queryCost μ (M.forwardWork z) r
def forwardMoment (μ : Measure F) (r : ℝ) (z : Z) := queryMoment μ (M.forwardWork z) r

theorem forwardMoment_measurable (μ : Measure F) [SFinite μ] (r : ℝ) :
    Measurable (M.forwardMoment μ r) := by
  have hm : Measurable fun p : Z × F => (M.forwardWork p.1 p.2 : ℝ≥0∞) ^ r :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞) ^ r)).comp M.measurableForwardWork
  exact hm.lintegral_prod_right'

theorem forwardCost_measurable (μ : Measure F) [SFinite μ] (hr : 0 < r) :
    Measurable (M.forwardCost μ r) := by
  have he : M.forwardCost μ r = fun z => M.forwardMoment μ r z ^ (1/r) :=
    funext fun z => queryCost_moment μ _ hr
  rw [he]
  exact (M.forwardMoment_measurable μ r).pow_const _

theorem fillWork_cost (μ : Measure F) [IsProbabilityMeasure μ]
    (z : Z) (j : ℕ) (hr : 1 ≤ r) :
    queryCost (iid μ j) (M.fillWork z j) r ≤ (2:ℝ≥0∞)^j * M.forwardCost μ r z := by
  let c := fun i : Slot j => fun t : Slot j → F => M.forwardWork z (t i)
  have hm (i : Slot j) : Measurable (c i) :=
    (M.measurableWorkAt z).comp (measurable_pi_apply i)
  have h : queryCost (iid μ j) (M.fillWork z j) r ≤
      ∑ i, queryCost (iid μ j) (c i) r := queryCost_sum _ hm hr
  have he (i : Slot j) : queryCost (iid μ j) (c i) r = M.forwardCost μ r z :=
    queryCost_comp (measurePreserving_eval (fun _ : Slot j => μ) i) (M.measurableWorkAt z) r
  simpa [he,Slot] using h

theorem fillWork_moment (μ : Measure F) [IsProbabilityMeasure μ]
    (z : Z) (j : ℕ) (hr : 1 ≤ r) :
    queryMoment (iid μ j) (M.fillWork z j) r ≤
      ENNReal.ofReal (((2:ℝ)^j)^r) * M.forwardMoment μ r z := by
  have hr' : 0 < r := by linarith
  have h := ENNReal.rpow_le_rpow (M.fillWork_cost μ z j hr) hr'.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr'.le,forwardCost,queryCost_pow _ _ hr',
    queryCost_pow _ _ hr'] at h
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr'.le,
    ENNReal.ofReal_pow (by norm_num)]
  simpa only [forwardMoment,ENNReal.ofReal_ofNat] using h

end Operations

variable {k : ℕ}

theorem draw_reverse_lintegral (μ : Measure F) (ν : Measure R)
    [IsProbabilityMeasure μ]
    {f : R → ℝ≥0∞} (hf : Measurable f) (hk : 0 < k) :
    (∫⁻ d, f d.2.1 ∂drawLaw ν μ k) = ∫⁻ w, f w ∂ν := by
  have hm : Measurable fun d : Draw R F => f d.2.1 :=
    measurable_draw fun _ => hf.comp measurable_fst
  rw [drawLaw_lintegral hm]
  have he (j : ℕ) : (∫⁻ p, f p.1 ∂ν.prod (iid μ j)) = ∫⁻ w, f w ∂ν := by
    have hq : Measurable fun p : R × (Slot j → F) => f p.1 := hf.comp measurable_fst
    rw [lintegral_prod _ hq.aemeasurable]
    simp
  simp_rw [he]
  rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg
    (fun j => (levelProb_pos hk j).le) (levelProb_hasSum hk).summable,
    (levelProb_hasSum hk).tsum_eq,ENNReal.ofReal_one,one_mul]

namespace Operations
variable (M : Operations Z F R)

def scoreMean (μ : Measure F) (z : Z) := ∫⁻ t, ENNReal.ofReal (M.S z t) ∂μ

def load (P : Measure Z) (μ : Measure F) (r : ℝ) :=
  ∫⁻ z, M.scoreMean μ z * M.forwardMoment μ r z ∂P

def weightedForward (P : Measure Z) (μ : Measure F) (r : ℝ) :=
  M.load P μ r ^ (1/r)

theorem scoreMean_measurable (μ : Measure F) [SFinite μ] :
    Measurable (M.scoreMean μ) :=
  M.measurableS.ennreal_ofReal.lintegral_prod_right'

def paidFill (d : Draw R F) :=
  M.ok.indicator (fun w => M.fillWork (M.state w) d.1 d.2.2) d.2.1

theorem paidFill_measurable : Measurable M.paidFill := by
  refine measurable_draw fun j => ?_
  have hf : Measurable fun d : R × (Slot j → F) => M.fillWork (M.state d.1) j d.2 :=
    measurable_curry_left (M.fillWork_measurable j) M.measurableState
  have he : (fun p => M.paidFill ⟨j,p⟩) =
      (Prod.fst ⁻¹' M.ok).indicator
        (fun p : R × (Slot j → F) => M.fillWork (M.state p.1) j p.2) := by
    ext d
    by_cases hd : d.1 ∈ M.ok
    · have hd' : d ∈ Prod.fst ⁻¹' M.ok := hd
      simp [paidFill,hd,hd']
    · have hd' : d ∉ Prod.fst ⁻¹' M.ok := hd
      simp [paidFill,hd,hd']
  rw [he]
  exact hf.indicator (M.measurableOK.preimage measurable_fst)

theorem drawWork_le (d : Draw R F) :
    M.drawWork d ≤ M.reverseWork d.2.1 + 2 + M.paidFill d := by
  by_cases hd : d.2.1 ∈ M.ok <;> simp [drawWork,paidFill,hd,add_assoc]

theorem cost_reverse (μ : Measure F) (ν : Measure R) [IsProbabilityMeasure μ]
    (hk : 0 < k) (hr : 0 < r) :
    queryCost (drawLaw ν μ k) (fun d => M.reverseWork d.2.1) r =
      queryCost ν M.reverseWork r := by
  have hf : Measurable (fun w => (M.reverseWork w : ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp M.measurableReverseWork
  rw [queryCost_moment _ _ hr,queryCost_moment _ _ hr,queryMoment,queryMoment,
    draw_reverse_lintegral μ ν hf hk]

theorem cost_decompose (μ : Measure F) (ν : Measure R) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hk : 0 < k) (hr : 1 ≤ r) :
    queryCost (tapeLaw ν μ k) M.work r ≤
      queryCost ν M.reverseWork r + 2 + queryCost (drawLaw ν μ k) M.paidFill r := by
  have := drawLaw_probability ν μ hk
  have hr' : 0 < r := by linarith
  have hm : Measurable (fun d : Draw R F => M.reverseWork d.2.1) :=
    measurable_draw fun _ => M.measurableReverseWork.comp measurable_fst
  have he : queryCost (tapeLaw ν μ k) M.work r =
      queryCost (drawLaw ν μ k) M.drawWork r :=
    queryCost_comp measurePreserving_fst M.drawWork_measurable r
  rw [he]
  refine (queryCost_mono _ M.drawWork_le _).trans ?_
  refine (queryCost_add _ (hm.add measurable_const) M.paidFill_measurable hr).trans ?_
  apply add_le_add_left
  refine (queryCost_add _ hm measurable_const hr).trans ?_
  rw [M.cost_reverse μ ν hk hr',queryCost_const _ _ hr']
  simp

variable {M} [IsProbabilityMeasure μ]

theorem ReverseLaw.load_bound (hR : M.ReverseLaw P μ ν) (r : ℝ) :
    (∫⁻ w in M.ok, M.forwardMoment μ r (M.state w) ∂ν) ≤ M.load P μ r := by
  have hf : Measurable fun p : Z × ℝ => M.forwardMoment μ r p.1 :=
    (M.forwardMoment_measurable μ r).comp measurable_fst
  refine (hR.lintegral hf).trans_le ?_
  have hq : Measurable fun p => M.density p * M.forwardMoment μ r (M.forwardPair p).1 :=
    M.measurableDensity.mul (hf.comp M.measurablePair)
  rw [lintegral_prod _ hq.aemeasurable]
  refine lintegral_mono fun z => ?_
  change (∫⁻ t, M.density (z,t) * M.forwardMoment μ r z ∂μ) ≤
    M.scoreMean μ z * M.forwardMoment μ r z
  have hm : Measurable fun t => M.density (z,t) :=
    M.measurableDensity.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ hm]
  refine mul_le_mul_left (lintegral_mono fun t => ENNReal.ofReal_mono ?_) _
  exact div_le_self (M.sPos _ _).le M.kLower

end Operations

namespace Operations
variable {M : Operations Z F R} [IsProbabilityMeasure μ]

/-- A failure of the reverse operation performs no forward work. The weight
of the state in the remaining cases is dictated by ReverseLaw. -/
theorem ReverseLaw.level_fill_moment (hR : M.ReverseLaw P μ ν)
    (j : ℕ) (hr : 1 ≤ r) :
    (∫⁻ p, (M.paidFill ⟨j,p⟩ : ℝ≥0∞)^r ∂ν.prod (iid μ j)) ≤
      ENNReal.ofReal (((2:ℝ)^j)^r) * M.load P μ r := by
  have hr' : 0 < r := by linarith
  have hm : Measurable (fun p => (M.paidFill ⟨j,p⟩ : ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp
      (M.paidFill_measurable.comp (draw_mk_measurable j))
  refine le_trans ?_ (mul_le_mul_right (hR.load_bound r) _)
  rw [lintegral_prod _ hm.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator M.measurableOK]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ M.ok
  · rw [Set.indicator_of_mem hw]
    simp only [paidFill,Set.indicator_of_mem hw]
    exact M.fillWork_moment μ (M.state w) j hr
  · simp [paidFill,hw,ENNReal.zero_rpow_of_pos hr']

theorem ReverseLaw.fill_moment (hR : M.ReverseLaw P μ ν)
    (hr : 1 ≤ r) (hk : 2*r < k) :
    queryMoment (drawLaw ν μ k) M.paidFill r ≤
      ENNReal.ofReal (Wr k r / W k) * M.load P μ r := by
  have hk' : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have hm : Measurable (fun d => (M.paidFill d : ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp M.paidFill_measurable
  rw [queryMoment,drawLaw_lintegral hm]
  have h := weighted_levelProb_hasSum hk
  have hpos (j : ℕ) : 0 ≤ levelProb k j * ((2:ℝ)^j)^r :=
    mul_nonneg (levelProb_pos hk' j).le (by positivity)
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos h.summable,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun j => ?_
  rw [ENNReal.ofReal_mul (levelProb_pos hk' j).le, mul_assoc]
  exact mul_le_mul_right (hR.level_fill_moment j hr) _

def fillFactor (k : ℕ) (r : ℝ) := (Wr k r / W k) ^ (1/r)

theorem fillFactor_nonneg (hk : 0 < k) (r : ℝ) : 0 ≤ fillFactor k r :=
  Real.rpow_nonneg (div_nonneg (Wr_nonneg hk r) (W_pos hk).le) _

theorem ReverseLaw.fill_cost (hR : M.ReverseLaw P μ ν)
    (hr : 1 ≤ r) (hk : 2*r < k) :
    queryCost (drawLaw ν μ k) M.paidFill r ≤
      ENNReal.ofReal (fillFactor k r) * M.weightedForward P μ r := by
  have hk' : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have hr' : 0 < r := by linarith
  have hdiv : 0 ≤ 1/r := by positivity
  rw [queryCost_moment _ _ hr', fillFactor, ← ENNReal.ofReal_rpow_of_nonneg
    (div_nonneg (Wr_nonneg hk' r) (W_pos hk').le) hdiv,weightedForward,
    ← ENNReal.mul_rpow_of_nonneg _ _ hdiv]
  exact ENNReal.rpow_le_rpow (hR.fill_moment hr hk) hdiv

theorem ReverseLaw.trial_cost [IsProbabilityMeasure ν] (hR : M.ReverseLaw P μ ν)
    (hr : 1 ≤ r) (hk : 2*r < k) :
    queryCost (tapeLaw ν μ k) M.work r ≤
      queryCost ν M.reverseWork r + 2 +
        ENNReal.ofReal (fillFactor k r) * M.weightedForward P μ r := by
  have hk' : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  exact (M.cost_decompose μ ν hk' hr).trans (add_le_add le_rfl (hR.fill_cost hr hk))

end Operations

end GaussianTilts.Allocation
