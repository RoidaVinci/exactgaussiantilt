module

public import GaussianTilts.PoolBlocks

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Plan
variable {p : Plan} {j : ℕ} {U : Type*} [MeasurableSpace U]
    {Ω : Type*} [MeasurableSpace Ω] {T : U → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

abbrev law (p : Plan) (j : ℕ) (μ : Measure Ω) := Measure.pi (fun _ : p.Slot j => μ)
def sample (p : Plan) (j : ℕ) (X : Ω → ℝ) (t : p.Slot j → Ω) : p.Scores j := X ∘ t

theorem sample_m (p : Plan) (j : ℕ) (hX : Measurable X) :
    Measurable (p.sample j X) :=
  Measurable.of_eval fun i => hX.comp (measurable_pi_apply i)

theorem left_m (p : Plan) (j : ℕ) : Measurable (p.left (U:=U) j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem right_m (p : Plan) (j : ℕ) : Measurable (p.right (U:=U) j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem reward_m (a : ℝ) (ht : Measurable T) {s : U → ℝ} (hs : Measurable s) :
    Measurable (fun x => reward a (T x) (s x)) :=
  (measurable_const.add ((hs.div ht).log)).max measurable_const

theorem cut_m (ht : Measurable T) {s : U → p.Scores j} (hs : Measurable s) :
    Measurable (fun x => p.cut (T x) j (s x)) :=
  measurable_const.min ((Allocation.expect_measurable fun i =>
    reward_m p.a ht ((measurable_pi_apply i).comp hs)).div_const _)

theorem G_m (ht : Measurable T) {s : U → p.Scores j} (hs : Measurable s) :
    Measurable (fun x => p.G (T x) j (s x)) := by
  induction j with
  | zero => exact cut_m ht hs
  | succ j ih =>
    exact (cut_m ht hs).max (((ih ((p.left_m j).comp hs)).add
      (ih ((p.right_m j).comp hs))).div_const _)

theorem prior_m (ht : Measurable T) {s : U → p.Scores j} (hs : Measurable s) :
    Measurable (fun x => p.prior (T x) j (s x)) := by
  cases j with
  | zero => exact measurable_const
  | succ j =>
    exact ((G_m ht ((p.left_m j).comp hs)).add
      (G_m ht ((p.right_m j).comp hs))).div_const _

theorem gain_m (ht : Measurable T) {s : U → p.Scores j} (hs : Measurable s) :
    Measurable (fun x => p.gain (T x) j (s x)) :=
  (G_m ht hs).sub (prior_m ht hs)

theorem split_law (p : Plan) (j : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun t => (p.left j t,p.right j t)) (p.law (j+1) μ)
      ((p.law j μ).prod (p.law j μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : p.Slot j ⊕ p.Slot j => μ)).comp
    (Allocation.reindex μ (p.pairing j))

theorem left_law (p : Plan) (j : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (p.left j) (p.law (j+1) μ) (p.law j μ) :=
  measurePreserving_fst.comp (p.split_law j μ)

theorem right_law (p : Plan) (j : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (p.right j) (p.law (j+1) μ) (p.law j μ) :=
  measurePreserving_snd.comp (p.split_law j μ)

def average (p : Plan) (j : ℕ) (X : Ω → ℝ) (t : p.Slot j → Ω) := 𝔼 i, X (t i)

theorem average_mean (hp : p.Valid) (j : ℕ) (hX : Integrable X μ) :
    (∫ t, p.average j X t ∂p.law j μ) = ∫ x, X x ∂μ := by
  let : Nonempty (p.Slot j) := ⟨⟨0,hp.size_pos j⟩⟩
  unfold average
  rw [Allocation.integral_expect (f:=fun (i : p.Slot j) (t : p.Slot j → Ω) => X (t i))]
  · refine Eq.trans ?_ (Fintype.expect_const (ι:=p.Slot j) (∫ x, X x ∂μ))
    exact Finset.expect_congr rfl fun i _ => integral_comp_eval
      (μ:=fun _ : p.Slot j => μ) (i:=i) hX.aestronglyMeasurable
  · exact fun i => integrable_comp_eval (μ:=fun _ : p.Slot j => μ) (i:=i) hX

theorem average_lp (p : Plan) (j : ℕ) (hX : MemLp X 2 μ) :
    MemLp (p.average j X) 2 (p.law j μ) := by
  unfold average
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  exact (memLp_finsetSum _ (f:=fun (i : p.Slot j) (t : p.Slot j → Ω) => X (t i))
    (fun i _ => hX.comp_measurePreserving (measurePreserving_eval (fun _ : p.Slot j => μ) i))).const_mul _

theorem average_var (hp : p.Valid) (j : ℕ) (hX : MemLp X 2 μ) :
    Var[p.average j X; p.law j μ] = Var[X; μ] / (p.size j:ℝ) := by
  have he : p.average j X = fun t => (p.size j:ℝ)⁻¹ *
      (∑ i : p.Slot j, fun u : p.Slot j → Ω => X (u i)) t := by
    ext t
    simp [average,Fintype.expect_eq_sum_div_card,Slot,div_eq_inv_mul]
  rw [he,variance_const_mul,variance_sum_pi (X:=fun _ : p.Slot j => X) (fun _ => hX)]
  have : 0 < (p.size j:ℝ) := by exact_mod_cast hp.size_pos j
  simp [Slot]
  field_simp

end Plan

end GaussianTilts.Paper.Balanced.Wrapper
