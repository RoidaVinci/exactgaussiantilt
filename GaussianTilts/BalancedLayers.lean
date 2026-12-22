module

public import GaussianTilts.BalancedScoreMap

@[expose] public section

/-! Integrating a fresh layer leaves all subsequent coordinates in
their original product law. The fresh half and normal increment are
outside the conditioning on the column gate. -/

open Classical
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters} {f : E d → ℝ}

def stage (P : Parameters) (f : E d → ℝ) (p : Pair d) (k i j : ℕ) (b : E d) :=
  ∫ t, log (score P f p t (k+1) i j b) ∂tapeLaw P d

def layerValue (P : Parameters) (f : E d → ℝ) (p : Pair d) (k i j : ℕ) (b : E d)
    (z : Layer P d i) :=
  ∫ t, log (score P f p (Function.update t i z) (k+1) i j b) ∂tapeLaw P d

def givenDraw (P : Parameters) (f : E d → ℝ) (p : Pair d) (k i j : ℕ) (b : E d)
    (D : Draw d (halfCount P i)) :=
  ∫ N, layerValue P f p k i j b (D,N) ∂nextLaw d

theorem score_refresh (P : Parameters) (f : E d → ℝ) (p : Pair d) (t : Tape P d)
    (k : ℕ) {r i : ℕ} (hr : r < i) (j : ℕ) (b : E d) (y : Layer P d r) :
    score P f p (Function.update t r y) k i j b = score P f p t k i j b := by
  induction k generalizing i j b with
  | zero => rfl
  | succ k ih =>
    rw [score,score]
    dsimp only
    rw [Function.update_of_ne hr.ne',ih (Nat.lt_succ_of_lt hr)]

theorem layer_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hp : Basic P) (hf : Measurable f) (p : Pair d) (k i j : ℕ) (b : E d)
    {Z : Ω → Layer P d i} (hZ : Measurable Z) :
    Integrable (fun x => layerValue P f p k i j b (Z x)) μ := by
  have h : Measurable (fun y : Ω × Tape P d => Function.update y.2 i (Z y.1)) :=
    (refresh_measurable i).comp ((hZ.comp measurable_fst).prodMk measurable_snd)
  exact (score_log_integrable (μ := μ.prod (tapeLaw P d)) hp hf p k i j b h).integral_prod_left

theorem given_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hp : Basic P) (hf : Measurable f) (p : Pair d) (k i j : ℕ) (b : E d)
    {D : Ω → Draw d (halfCount P i)} (hD : Measurable D) :
    Integrable (fun x => givenDraw P f p k i j b (D x)) μ := by
  have h : Measurable (fun y : Ω × Next d => (D y.1,y.2)) :=
    (hD.comp measurable_fst).prodMk measurable_snd
  exact (layer_integrable (μ := μ.prod (nextLaw d)) hp hf p k i j b h).integral_prod_left

theorem stage_eq (hp : Basic P) (hf : Measurable f) (p : Pair d)
    (k i j : ℕ) (b : E d) :
    stage P f p k i j b =
      𝔼 ε, ∫ G, givenDraw P f p k i j b (ε,G) ∂stdGaussian (Columns d (halfCount P i)) := by
  have he : stage P f p k i j b =
      ∫ z, layerValue P f p k i j b z ∂layerLaw P d i :=
    fresh_integral (layerLaw P d) i
      ((score_map P hf measurable_const measurable_id (k+1) i j measurable_const).log)
      (score_log_integrable hp hf p k i j b measurable_id)
  have hi : Integrable (layerValue P f p k i j b) (layerLaw P d i) :=
    layer_integrable hp hf p k i j b measurable_id
  have hj : Integrable (givenDraw P f p k i j b) (drawLaw d (halfCount P i)) :=
    given_integrable hp hf p k i j b measurable_id
  rw [he,integral_prod _ hi]
  change (∫ D, givenDraw P f p k i j b D ∂drawLaw d (halfCount P i)) = _
  rw [integral_prod _ hj,fair_expect]

theorem layer_pay (hp : Basic P) (hf : Measurable f) (p : Pair d)
    (k i j : ℕ) (b : E d) (z : Layer P d i) :
    log (payment P i z.1.1 (readings P f p i j b z.1)) ≤ layerValue P f p k i j b z := by
  let M := payment P i z.1.1 (readings P f p i j b z.1)
  have hm : 0 < M := (hp.floor_pos _).trans_le (payment_low hp _ _ _)
  have hu : Measurable (fun t : Tape P d => Function.update t i z) :=
    (refresh_measurable i).comp (measurable_const.prodMk measurable_id)
  have h : (∫ _t, log M ∂tapeLaw P d) ≤ layerValue P f p k i j b z := by
    refine integral_mono (integrable_const _) (score_log_integrable hp hf p k i j b hu)
      (fun t => log_le_log hm ?_)
    simpa [M] using score_low hp f p (Function.update t i z) k i j b
  simpa [M] using h

theorem given_pay (hp : Basic P) (hf : Measurable f) (p : Pair d)
    (k i j : ℕ) (b : E d) (D : Draw d (halfCount P i)) :
    log (payment P i D.1 (readings P f p i j b D)) ≤ givenDraw P f p k i j b D := by
  have hi := layer_integrable (μ := nextLaw d) hp hf p k i j b
    (Z := fun N => (D,N)) (measurable_const.prodMk measurable_id)
  have h := integral_mono (integrable_const (log (payment P i D.1 (readings P f p i j b D))))
    hi (fun N => layer_pay hp hf p k i j b (D,N))
  simpa using! h

theorem layer_future (hp : Basic P) (hf : Measurable f) (p : Pair d)
    (k i j : ℕ) (b : E d) (D : Draw d (halfCount P i)) (N : Next d)
    (hpass : passes P (radius p) i (statistic D.1 (readings P f p i j b D))) :
    stage P f p k (i+1) (child j N.1) (jitter P i b N.2) ≤
      layerValue P f p (k+1) i j b (D,N) := by
  have hu : Measurable (fun t : Tape P d => Function.update t i (D,N)) :=
    (refresh_measurable i).comp (measurable_const.prodMk measurable_id)
  refine integral_mono (score_log_integrable hp hf p k _ _ _ measurable_id)
    (score_log_integrable hp hf p (k+1) i j b hu) fun t => log_le_log
      (score_pos hp _ _ _ _ _ _ _) ?_
  conv_rhs => rw [score]
  dsimp only
  rw [Function.update_self]
  dsimp only
  rw [ite_eq_left hpass,score_refresh _ _ _ _ _ (Nat.lt_succ_self _)]
  exact le_add_of_nonneg_left ((hp.floor_pos _).le.trans (payment_low hp _ _ _))

end GaussianTilts.Paper.Balanced.Arc
