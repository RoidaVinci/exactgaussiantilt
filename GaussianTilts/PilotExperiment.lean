module

public import GaussianTilts.PilotPosterior

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! One independent experiment from the Gaussian start. Its final answer is
a single Bernoulli variable and its true mean is the analytic labelProbability. -/

variable {d : ℕ} {L ξ r D : ℝ} {f : Space d → ℝ} {P : Sampler d}

def startPoint (d : ℕ) (z : ℝ × ℝ) := gaussianDraw d z.2
@[fun_prop] theorem startPoint_m (d : ℕ) : Measurable (startPoint d) :=
  (gaussianDraw_m d).comp measurable_snd

def chainProgram (P : Sampler d) (L : ℝ) : ℕ → Randomized d ℝ (Space d)
  | 0 => Program.pure _ (startPoint d) (startPoint_m d)
  | n+1 => link (chainProgram P L n) (transitionProgram P L)

def chainExecution (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (n : ℕ) :
    Execution (chainProgram P L n) f r ((n:ℝ)*unitCost D) :=
  Nat.rec (motive := fun n => Execution (chainProgram P L n) f r ((n:ℝ)*unitCost D))
    ((Execution.pure f hr (startPoint_m d)).relax (by simp))
    (fun n U => (U.link (transitionExecution hL hf hr hD hP) hr).relax
      (by rw [Nat.cast_succ,add_mul,one_mul])) n

theorem chain_mean (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (n : ℕ) (a : ℝ)
    {v : Space d → ℝ} (hv : BM v) :
    (∫ t, v ((chainExecution hL hf hr hD hP n).value a t) ∂seedLaw) =
      ∫ x, walk f L a v n x ∂gaussian d := by
  induction n generalizing v with
  | zero => exact gaussianDraw_integral hv.meas
  | succ n ih =>
    refine ((chainExecution hL hf hr hD hP n).link_mean
      (transitionExecution hL hf hr hD hP) hr a hv).trans ?_
    simp_rw [transition_mean hL hf hr hD hP _ _ hv]
    rw [walk_succ']
    exact ih (hv.step hL hf a)

def coin (p t : ℝ) : Bool :=
  if (Program.uniformSeed t : ℝ) ≤ p then true else false

theorem coin_m {X : Type} [MeasurableSpace X] {p t : X → ℝ}
    (hp : Measurable p) (ht : Measurable t) : Measurable fun x => coin (p x) (t x) :=
  Measurable.ite (measurableSet_le
    (measurable_subtypeVal.comp (Program.uniformSeed_measurable.comp ht)) hp)
    measurable_const measurable_const

theorem coin_mean (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∫ t, bit (coin p t) ∂seedLaw) = p := by
  let u : unitInterval := ⟨p,hp,hp'⟩
  have he : {t | coin p t = true} = Program.uniformSeed ⁻¹' Iic u := by
    ext t
    simp only [mem_ofPred_eq, coin, mem_preimage, mem_Iic, ite_eq_left_iff,
      Bool.false_eq_true, imp_false, not_not]
    rfl
  rw [bit_integral (Y := coin p) (coin_m (t := fun t => t) measurable_const measurable_id), he,
    Program.uniformSeed_law.measureReal_preimage measurableSet_Iic.nullMeasurableSet,
    measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal hp]

def tossInput (z : Position d × ℝ) := z.1.2
def tossResult (z : (Position d × ℝ) × ℝ) := coin (fraction (z.2 - z.1.1.1)) z.1.2

@[fun_prop] theorem tossInput_m : Measurable (tossInput (d := d)) := measurable_fst.snd
@[fun_prop] theorem tossResult_m : Measurable (tossResult (d := d)) := by
  unfold tossResult
  apply coin_m
  · unfold fraction
    fun_prop
  · fun_prop

def tossProgram (d : ℕ) : Randomized d (Position d) Bool :=
  (Program.query tossInput tossInput_m).map tossResult tossResult_m

def tossExecution (hf : Measurable f) (hr : 1 ≤ r) : Execution (tossProgram d) f r 1 :=
  (Execution.query hf hr tossInput_m).map tossResult_m

theorem toss_mean (hf : Measurable f) (hr : 1 ≤ r) (a : ℝ) (x : Space d) :
    (∫ t, bit ((tossExecution hf hr).value (a,x) t) ∂seedLaw) = label f a x :=
  coin_mean (fraction (f x-a)) (fraction_pos _).le (fraction_lt_one _).le

def experimentProgram (P : Sampler d) (L : ℝ) (n : ℕ) : Randomized d ℝ Bool :=
  link (chainProgram P L n) (tossProgram d)

def experimentExecution (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) {n : ℕ} (hn : 0 < n) :
    Execution (experimentProgram P L n) f r (experimentCost (unitCost D) n) :=
  ((chainExecution hL hf hr hD hP n).link (tossExecution hf.1 hr) hr).relax
    (by unfold experimentCost; have : (1:ℝ) ≤ n := by exact_mod_cast hn
        linarith)

theorem bit_bm : BM bit := by
  refine ⟨bit_measurable,1,fun b => ?_⟩
  cases b <;> norm_num [bit]

theorem experiment_law (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) {n : ℕ} (hn : 0 < n) (a : ℝ) :
    seedLaw.real {t | (experimentExecution hL hf hr hD hP hn).value a t = true} =
      labelProbability f L a n := by
  rw [← bit_integral ((experimentExecution hL hf hr hD hP hn).value_m a)]
  refine ((chainExecution hL hf hr hD hP n).link_mean
    (tossExecution hf.1 hr) hr a bit_bm).trans ?_
  simp_rw [toss_mean hf.1 hr]
  exact chain_mean hL hf hr hD hP n a (label_bm hf.1 a)

end GaussianTilts.Pilot
