module

public import GaussianTilts.PoolCap

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Leave

scoped instance indexMeasurable : MeasurableSpace Index := ⊤
scoped instance indexSingleton : MeasurableSingletonClass Index := ⟨fun _ => trivial⟩

abbrev Choice := Unit ⊕ Index ⊕ Index

scoped instance choiceSingleton : MeasurableSingletonClass Choice where
  measurableSet_singleton x := by
    rcases x with x|x|x
    · simpa using (measurableSet_singleton x).inl_image (β:=Index ⊕ Index)
    · simpa using ((measurableSet_singleton x).inl_image (β:=Index)).inr_image (α:=Unit)
    · simpa using ((measurableSet_singleton x).inr_image (α:=Index)).inr_image (α:=Unit)

def plain (p : Plan) (y : Values) (i : Index) :=
  if 4.25 < height y i then 4.65*p.total else 0

def direct (y : Values) (i : Index) := min (exp (height y i)) limit

def raw (p : Plan) (y : Values) : Choice → ℝ :=
  Sum.elim (fun _ => width p - ∑ i, allot p y i)
    (Sum.elim (direct y) (plain p y))

def prob (p : Plan) (y : Values) (i : Choice) := ENNReal.ofReal (raw p y i / width p)

variable {p : Plan}

theorem height_m (i : Index) : Measurable fun y => height y i :=
  (measurable_pi_apply i).sub ((Allocation.expect_measurable fun j =>
    (measurable_pi_apply (rest i j)).exp).log)

theorem direct_m (i : Index) : Measurable fun y => direct y i :=
  (height_m i).exp.min measurable_const

theorem plain_m (p : Plan) (i : Index) : Measurable fun y => plain p y i :=
  Measurable.ite (measurableSet_lt measurable_const (height_m i)) measurable_const measurable_const

theorem allot_m (p : Plan) (i : Index) : Measurable fun y => allot p y i :=
  (direct_m i).add (plain_m p i)

theorem raw_m (p : Plan) (i : Choice) : Measurable fun y => raw p y i := by
  rcases i with _|i|i
  · exact measurable_const.sub (Finset.measurable_fun_sum _ fun j _ => allot_m p j)
  · exact direct_m i
  · exact plain_m p i

theorem raw_nonneg (hp : p.Valid) (y : Values) (i : Choice) : 0 ≤ raw p y i := by
  rcases i with _|i|i
  · exact sub_nonneg.mpr (cap_bound hp y)
  · exact le_min (exp_pos _).le limit_pos.le
  · change 0 ≤ plain p y i
    unfold plain
    split
    · exact mul_nonneg (by norm_num) hp.total_pos.le
    · exact le_rfl

theorem raw_sum (p : Plan) (y : Values) : ∑ i, raw p y i = width p := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  simp only [raw,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
  exact sub_add_cancel _ _

theorem prob_sum (hp : p.Valid) (y : Values) : ∑ i, prob p y i = 1 := by
  unfold prob
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    div_nonneg (raw_nonneg hp y i) (width_pos hp).le),← Finset.sum_div,raw_sum,
    div_self (width_pos hp).ne',ENNReal.ofReal_one]

def kernel (p : Plan) : Kernel Values Choice where
  toFun y := Measure.sum fun i => prob p y i • Measure.dirac i
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.sum_apply _ hs,smul_apply,smul_eq_mul,tsum_fintype]
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((raw_m p i).div_const _).ennreal_ofReal.mul measurable_const

theorem markov (hp : p.Valid) : IsMarkovKernel (kernel p) := by
  refine ⟨fun y => ⟨?_⟩⟩
  change (Measure.sum fun i => prob p y i • Measure.dirac i) univ = 1
  simpa using prob_sum hp y

/-- The categorical choice uses a fresh uniform seed. A point is either
accepted immediately, passed to a plain mark, or rejected. -/
theorem exists_draw (hp : p.Valid) :
    ∃ q : Values → unitInterval → Choice,
      Measurable (Function.uncurry q) ∧
      ∀ y, (volume : Measure unitInterval).map (q y) = kernel p y := by
  have := markov hp
  exact (kernel p).exists_measurable_map_eq_unitInterval

def draw (hp : p.Valid) := (exists_draw hp).choose

theorem draw_m (hp : p.Valid) : Measurable (Function.uncurry (draw hp)) :=
  (exists_draw hp).choose_spec.1

theorem draw_fixed_m (hp : p.Valid) (y : Values) : Measurable (draw hp y) :=
  (draw_m hp).comp (measurable_const.prodMk measurable_id)

theorem draw_law (hp : p.Valid) (y : Values) (g : Choice → ℝ≥0∞)
    (hz : g (.inl ()) = 0) :
    ENNReal.ofReal (width p) * (∫⁻ u, g (draw hp y u)) =
      (∑ i, ENNReal.ofReal (direct y i)*g (.inr (.inl i))) +
      (∑ i, ENNReal.ofReal (plain p y i)*g (.inr (.inr i))) := by
  have he : (volume : Measure unitInterval).map (draw hp y) = kernel p y :=
    (exists_draw hp).choose_spec.2 y
  rw [← lintegral_map (measurable_of_countable g) (draw_fixed_m hp y),he]
  have h (i : Choice) :
      ENNReal.ofReal (width p) * (prob p y i * g i) =
        ENNReal.ofReal (raw p y i) * g i := by
    rw [prob,← mul_assoc,← ENNReal.ofReal_mul (width_pos hp).le,
      mul_div_cancel₀ _ (width_pos hp).ne']
  change ENNReal.ofReal _ * (∫⁻ i, g i ∂Measure.sum fun j => prob p y j • Measure.dirac j) = _
  simp only [lintegral_sum_measure,tsum_fintype,lintegral_smul_measure,smul_eq_mul,
    lintegral_dirac,Finset.mul_sum,h]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique]
  rw [show (default:Unit) = () from rfl,hz,mul_zero,zero_add]
  rfl

end Leave

end GaussianTilts.Paper.Balanced.Wrapper
