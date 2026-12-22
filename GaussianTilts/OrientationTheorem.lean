module

public import GaussianTilts.OrientationAllocation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation.SignDP

/-! The sign sampler and its reported density give the same acceptance
probability as summing over all orientations using the stored scores. -/

variable {j k : ℕ}

/-- Acceptance conditional on the particular output of the forward pass.
The block consists of scores divided by the target weight. -/
def testRate (k : ℕ) (x : Block (j+1)) (t : Tape (2^j)) :=
  let a := redraw k x t
  increment a.1 / (weight k (j+1) * avg a.1 * a.2)

theorem testRate_eq (k : ℕ) (x : Block (j+1)) (t : Tape (2^j)) :
    testRate k x t = accept k (redraw k x t).1 := by
  dsimp only [testRate]
  rw [redraw_density]
  rfl

theorem testRate_measurable (k j : ℕ) : Measurable (Function.uncurry (testRate (j:=j) k)) := by
  have he : Function.uncurry (testRate (j:=j) k) =
      accept k ∘ Prod.fst ∘ Function.uncurry (redraw (j:=j) k) :=
    funext fun _ => testRate_eq _ _ _
  rw [he]
  exact accept_measurable.comp (redraw_measurable k j).fst

theorem testRate_mem (hk : 0 < k) {x : Block (j+1)} (hx : valid x) (t : Tape (2^j)) :
    testRate k x t ∈ Set.Icc (0:ℝ) 1 :=
  (testRate_eq k x t).symm ▸ accept_mem hk (redraw_valid k hx t)

theorem testRate_average (k : ℕ) (x : Block (j+1)) :
    (∫ t, testRate k x t ∂uniforms (2^j)) = acceptOrbit k x := by
  simp_rw [testRate_eq]
  exact redraw_test k x (fun q => accept k q.1)

def passes (k : ℕ) (x : Block (j+1)) :=
  {t : Tape (2^j) × ℝ | t.2 ∈ Set.Ioc 0 (testRate k x t.1)}

theorem testRate_at (k : ℕ) (x : Block (j+1)) : Measurable (testRate k x) :=
  measurable_curry_fixed (testRate_measurable k j) x

theorem passes_measurable (k : ℕ) (x : Block (j+1)) : MeasurableSet (passes k x) := by
  have hm : Measurable (fun t : Tape (2^j) × ℝ => testRate k x t.1) :=
    (testRate_at k x).comp measurable_fst
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd hm)

/-- The appendix's dynamic program with fresh final uniform gives precisely
the acceptance probability used in the allocation proof. -/
theorem acceptance_probability (hk : 0 < k) {x : Block (j+1)} (hx : valid x) :
    ((uniforms (2^j)).prod unitUniform) (passes k x) = ENNReal.ofReal (acceptOrbit k x) := by
  have hm := testRate_at k x
  rw [Measure.prod_apply (passes_measurable k x),← testRate_average,
    ofReal_integral_eq_lintegral_ofReal (integrable_unit hm (testRate_mem hk hx))
      (Eventually.of_forall fun t => (testRate_mem hk hx t).1)]
  exact lintegral_congr fun t => uniform_pass (testRate_mem hk hx t)

end GaussianTilts.Allocation.SignDP
