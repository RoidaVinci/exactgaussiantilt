module

public import GaussianTilts.BalancedBounded

@[expose] public section

/-! Measurability in all pool parameters, jitter and tapes. -/

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

open Classical

variable {d n : ℕ} {P : Parameters} {f : E d → ℝ}
variable {Ω : Type} [MeasurableSpace Ω]

theorem readings_map (P : Parameters) (hf : Measurable f) {p : Ω → Pair d}
    (hp : Measurable p) (i j : ℕ) {b : Ω → E d} (hb : Measurable b)
    {D : Ω → Draw d (halfCount P i)} (hD : Measurable D) :
    Measurable (fun x => readings P f (p x) i j (b x) (D x)) := by
  have he (k : Fin (2 * halfCount P i)) : Measurable
      (fun x => weight (D x).1 k) := (measurable_of_countable
        (fun ε : Word (halfCount P i) => weight ε k)).comp hD.fst
  have hc (k : Fin (2 * halfCount P i)) : Measurable
      (fun x => (D x).2 k) := (PiLp.continuous_apply 2 (fun _ => E d) k).measurable.comp hD.snd
  have hv : Measurable (fun x => velocity (D x).1 (D x).2) := by
    unfold velocity
    exact Finset.measurable_sum _ fun k _ => (he k).smul (hc k)
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  refine Measurable.of_eval fun k => ?_
  change Measurable (fun x => probe P f i (center (p x) i j (b x))
    ((D x).2 k - weight (D x).1 k • velocity (D x).1 (D x).2 +
      weight (D x).1 k • tangent (p x) i j))
  have ht : Measurable (fun x => tangent (p x) i j) :=
    (Local.speed_cont _).measurable.comp hp
  have hV := ((hc k).sub ((he k).smul hv)).add ((he k).smul ht)
  have hC : Measurable (fun x => center (p x) i j (b x)) := by
    unfold center position
    fun_prop
  unfold probe
  exact (hf.comp (hC.add ((measurable_const (a := scale P d i)).smul hV))).div_const _

theorem statistic_map {ε : Ω → Word n} {a : Ω → E (2*n)}
    (hε : Measurable ε) (ha : Measurable a) :
    Measurable (fun x => statistic (ε x) (a x)) := by
  unfold statistic
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((measurable_of_countable (fun u : Word n => weight u k)).comp hε).mul
    ((PiLp.continuous_apply 2 _ k).measurable.comp ha)

theorem likelihood_map {ε : Ω → Word n} {a : Ω → E (2*n)}
    (_hn : 0 < n) (hε : Measurable ε) (ha : Measurable a) (l : ℝ) :
    Measurable (fun x => likelihood (ε x) l (a x)) := by
  have hm : Measurable (normalizer n l) := by
    unfold normalizer statistic
    simp only [Fintype.expect_eq_sum_div_card]
    fun_prop
  exact ((measurable_const (a := l)).mul (statistic_map hε ha)).exp.div (hm.comp ha)

theorem payment_map (P : Parameters) (i : ℕ)
    {ε : Ω → Word (halfCount P i)} {a : Ω → E (size P i)}
    (hε : Measurable ε) (ha : Measurable a) :
    Measurable (fun x => payment P i (ε x) (a x)) := by
  cases i with
  | zero =>
    exact (measurable_const.add (measurable_const.mul
      (likelihood_map (halfCount_pos _ _) hε ha _))).add
        (measurable_const.mul (likelihood_map (halfCount_pos _ _) hε ha _))
  | succ i =>
    exact measurable_const.mul (measurable_const.add
      (likelihood_map (halfCount_pos _ _) hε ha _))

theorem passes_set {p : Ω → Pair d} (hp : Measurable p) (i : ℕ)
    {v : Ω → ℝ} (hv : Measurable v) : MeasurableSet {x | passes P (radius (p x)) i (v x)} := by
  cases i with
  | zero => exact measurableSet_lt measurable_const hv
  | succ i =>
    have hr : Measurable (fun x => radius (p x)) := by unfold radius; fun_prop
    exact (measurableSet_lt measurable_const hv).inter (measurableSet_lt measurable_const hr)

theorem score_map (P : Parameters) (hf : Measurable f) {p : Ω → Pair d}
    (hp : Measurable p) {t : Ω → Tape P d} (ht : Measurable t) (k i j : ℕ)
    {b : Ω → E d} (hb : Measurable b) :
    Measurable (fun x => score P f (p x) (t x) k i j (b x)) := by
  induction k generalizing i j b with
  | zero => exact measurable_const
  | succ k ih =>
    have hm := (measurable_pi_apply (X := Layer P d) i).comp ht
    have ha := readings_map P hf hp i j hb hm.fst
    have hc := payment_map P i hm.fst.fst ha
    have hs := passes_set (P := P) hp i (statistic_map hm.fst.fst ha)
    have hu : Measurable (fun x => jitter P i (b x) (t x i).2.2) :=
      hb.add ((measurable_const (a := step P d i)).smul hm.snd.snd)
    have hm' : Measurable (fun x => score P f (p x) (t x) k (i+1)
        (child j (t x i).2.1) (jitter P i (b x) (t x i).2.2)) := by
      have he (x : Ω) : score P f (p x) (t x) k (i+1) (child j (t x i).2.1)
          (jitter P i (b x) (t x i).2.2) = if (t x i).2.1 = true then
            score P f (p x) (t x) k (i+1) (2*j+1) (jitter P i (b x) (t x i).2.2) else
            score P f (p x) (t x) k (i+1) (2*j) (jitter P i (b x) (t x i).2.2) := by
        unfold child
        split <;> rfl
      simp only [he]
      exact Measurable.ite (measurableSet_eq_fun hm.snd.fst (measurable_const (a := true)))
        (ih _ _ hu) (ih _ _ hu)
    simp only [score]
    exact hc.add (Measurable.ite hs hm' measurable_const)

theorem score_log_integrable (hp : Basic P) (hf : Measurable f) (p : Pair d) (k i j : ℕ)
    (b : E d) {μ : Measure Ω} [IsFiniteMeasure μ] {t : Ω → Tape P d} (ht : Measurable t) :
    Integrable (fun x => log (score P f p (t x) (k+1) i j b)) μ :=
  (integrable_const (logBound P k i)).mono'
    (score_map P hf measurable_const ht _ _ _ measurable_const).log.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact score_log_bound hp _ _ _ _ _ _ _)

end GaussianTilts.Paper.Balanced.Arc
