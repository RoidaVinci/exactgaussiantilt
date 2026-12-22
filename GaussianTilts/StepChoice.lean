module

public import GaussianTilts.StepBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-! Stored pilot values determine a finite probability kernel. Its uniform
seed is independent of all slots. No reevaluation of an oracle is involved. -/

scoped instance indexMeasurable (m : ℕ) : MeasurableSpace (Index m) := ⊤
scoped instance indexSingleton (m : ℕ) : MeasurableSingletonClass (Index m) := ⟨fun _ => trivial⟩

abbrev Values (m : ℕ) := Index m → ℝ

def wt (a : Values m) (i : Index m) := Real.exp (clip (a i))
def prob (a : Values m) (i : Index m) := wt a i / ∑ j, wt a j
def central (a : Values m) := (m+1:ℝ) * prob a none

theorem wt_meas (i : Index m) : Measurable fun a => wt a i :=
  (clip_lip.continuous.measurable.comp (measurable_pi_apply i)).exp

theorem prob_meas (i : Index m) : Measurable fun a => prob a i :=
  (wt_meas i).div (Finset.measurable_fun_sum _ fun j _ => wt_meas j)

theorem central_meas : Measurable (central (m:=m)) := measurable_const.mul (prob_meas _)

theorem prob_sum (a : Values m) : ∑ i, ENNReal.ofReal (prob a i) = 1 := by
  have hp (i) : 0 < wt a i := Real.exp_pos _
  have ht : 0 < ∑ j, wt a j := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  unfold prob
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hp i).le ht.le),
    ← Finset.sum_div,div_self ht.ne', ENNReal.ofReal_one]

def slotKernel (m : ℕ) : Kernel (Values m) (Index m) where
  toFun a := Measure.sum fun i => ENNReal.ofReal (prob a i) • Measure.dirac i
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.sum_apply _ hs,smul_apply,smul_eq_mul,tsum_fintype]
    exact Finset.measurable_fun_sum _ fun i _ =>
      (prob_meas i).ennreal_ofReal.mul measurable_const

instance slotMarkov (m : ℕ) : IsMarkovKernel (slotKernel m) := by
  refine ⟨fun a => ⟨?_⟩⟩
  change (Measure.sum fun i => ENNReal.ofReal (prob a i) • Measure.dirac i) Set.univ = 1
  simpa using prob_sum a

def pick (a : Values m) (u : unitInterval) : Index m :=
  (slotKernel m).exists_measurable_map_eq_unitInterval.choose a u

theorem pick_meas : Measurable (Function.uncurry (pick (m:=m))) :=
  (slotKernel m).exists_measurable_map_eq_unitInterval.choose_spec.1

theorem pick_law (a : Values m) (H : Index m → ℝ≥0∞) :
    (∫⁻ u : unitInterval, H (pick a u)) = ∑ i, ENNReal.ofReal (prob a i) * H i := by
  have he : (volume : Measure unitInterval).map (pick a) = slotKernel m a :=
    (slotKernel m).exists_measurable_map_eq_unitInterval.choose_spec.2 a
  have hm : Measurable (pick a) := pick_meas.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_map (measurable_of_countable H) hm,he]
  change (∫⁻ i, H i ∂Measure.sum fun j => ENNReal.ofReal (prob a j) • Measure.dirac j) = _
  simp [lintegral_smul_measure]

def values (p : Sensor d Ω) (t : Batch d Ω m) : Values m := fun i => p.estimate (t i)

theorem values_meas (p : Sensor d Ω) : Measurable (values p (m:=m)) :=
  Measurable.of_eval fun i => p.hm.comp (measurable_pi_apply i)

theorem central_eq (p : Sensor d Ω) (t : Batch d Ω m) :
    central (values p t) = p.R t := by rw [p.R_prob]; rfl

theorem index_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a : X → Index m → Y} {i : X → Index m} (ha : Measurable a) (hi : Measurable i) :
    Measurable (fun x => a x (i x)) := by
  have hm : Measurable (fun p : (Index m → Y) × Index m => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact hm.comp (ha.prodMk hi)

theorem swap_joint {X : Type} [MeasurableSpace X] {i : X → Index m}
    {t : X → Batch d Ω m} (hi : Measurable i) (ht : Measurable t) :
    Measurable (fun x => swap (i x) (t x)) := by
  have hu : Measurable (fun p : Batch d Ω m × Index m => swap p.2 p.1) :=
    measurable_from_prod_countable_left fun i => swap_meas i
  exact hu.comp (ht.prodMk hi)

end Step
end GaussianTilts
