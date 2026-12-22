module

public import GaussianTilts.ProbeWitnessTrial

@[expose] public section

/-! The marked block retains its product law when conditioning on its level. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.First

open Arc Allocation.Restart

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {p : Plan} {d : ℕ}

def basePoint (i : ℕ) (z : Forward d × Pool d) := precenter z.1.2 i z.2.1

theorem basePoint_m (d i : ℕ) : Measurable (basePoint (d := d) i) :=
  ((measurable_const (a := Real.cos (Arc.width d i))).smul measurable_snd.fst).add
    ((path_meas i).snd.comp measurable_fst.snd)

abbrev centreLaw (d i : ℕ) := ((forwardLaw d).prod (poolLaw d)).map (basePoint i)
abbrev panelLaw (d i : ℕ) := (centreLaw d i).prod (stdGaussian (Columns d (halfCount fast i)))

theorem centre_probability (hd : 0 < d) (i : ℕ) : IsProbabilityMeasure (centreLaw d i) := by
  let := forward_probability hd
  constructor
  rw [centreLaw,Measure.map_apply (basePoint_m d i) MeasurableSet.univ,preimage_univ,measure_univ]

theorem marked_law (hd : 0 < d) (i : ℕ) :
    MeasurePreserving (markedPanel i) (branchLaw d i) (panelLaw d i) := by
  let := forward_probability hd
  have hc : MeasurePreserving (basePoint i) ((forwardLaw d).prod (poolLaw d))
      (centreLaw d i) := ⟨basePoint_m d i,rfl⟩
  have hm := (measurePreserving_prodAssoc (forwardLaw d) (poolLaw d)
    ((stdGaussian (Columns d (halfCount fast i))).prod (stdGaussian (E d)))).symm
  exact ((hc.prod measurePreserving_fst).comp hm).comp measurePreserving_fst

def observeLevel (i : ℕ) (φ : Panel d i → ℝ≥0∞) (v : Entry d) :=
  if level v = some i then φ (block i v) else 0

theorem observe_m (i : ℕ) {φ : Panel d i → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (observeLevel i φ) :=
  Measurable.ite ((level_m d) (measurableSet_singleton (some i)))
    (hφ.comp (block_m d i)) measurable_const

theorem branch_integral (hd : 0 < d) (i : ℕ) {φ : Panel d i → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ r, observeLevel i φ (.inr r) ∂reverseLaw d) =
      branchMass i * ∫⁻ w, φ w ∂panelLaw d i := by
  rw [reverse_integral (F := fun r => observeLevel i φ (.inr r))
    ((observe_m i hφ).comp measurable_inr)]
  have hz : observeLevel i φ (.inr (.inl ())) = 0 := by
    unfold observeLevel
    exact ite_eq_right (by change (none : Option ℕ) ≠ some i; simp)
  rw [hz,mul_zero,zero_add,tsum_eq_single i]
  · simp only [weighted,observeLevel,level_put,ite_true,block_put,
      (marked_law hd i).lintegral_comp hφ,branchMass,add_mul]
  · intro k hk
    simp only [weighted,observeLevel,level_put,Option.some.injEq,ite_eq_right hk,
      lintegral_zero,mul_zero,zero_add]

abbrev entryLaw (p : Plan) (d : ℕ) := Start.law d p (forwardLaw d) (reverseLaw d)

theorem entry_integral (hd : 0 < d) (p : Plan) (i : ℕ)
    {φ : Panel d i → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ v, observeLevel i φ v ∂entryLaw p d) = ENNReal.ofReal p.total *
      (branchMass i * ∫⁻ w, φ w ∂panelLaw d i) := by
  rw [entryLaw,Start.integral_law _ _ _ (observe_m i hφ),branch_integral hd i hφ]
  have hz (v : Leave.Ordinary d (Forward d)) : observeLevel i φ (.inl v) = 0 := by
    unfold observeLevel
    exact ite_eq_right (by change (none : Option ℕ) ≠ some i; simp)
  simp only [hz,lintegral_zero,mul_zero,zero_add]

end GaussianTilts.Paper.Balanced.Wrapper.First
