module

public import Mathlib.Probability.Independence.InfinitePi
public import GaussianTilts.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! Independent restarts. A trial is fully described by its success event E,
its report and the number of queries it used on the given tape. Failure is
allowed to depend arbitrarily on the work of its own trial. -/

namespace Restart
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω} {out : Ω → Z}

abbrev stream (μ : Measure Ω) [IsProbabilityMeasure μ] :=
  Measure.infinitePi (fun _ : ℕ => μ)

def reach (E : Set Ω) (n : ℕ) : Set (ℕ → Ω) := {t | ∀ i < n, t i ∉ E}
def hit (E : Set Ω) (n : ℕ) : Set (ℕ → Ω) := {t | t ∈ reach E n ∧ t n ∈ E}
def stops (E : Set Ω) : Set (ℕ → Ω) := {t | ∃ n, t n ∈ E}

theorem reach_measurable (hE : MeasurableSet E) (n : ℕ) : MeasurableSet (reach E n) := by
  simp only [reach, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    ((measurable_pi_apply i) hE).compl

theorem hit_measurable (hE : MeasurableSet E) (n : ℕ) : MeasurableSet (hit E n) :=
  (reach_measurable hE n).inter ((measurable_pi_apply n) hE)

theorem stops_measurable (hE : MeasurableSet E) : MeasurableSet (stops E) := by
  simp only [stops, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => measurable_pi_apply n hE

/-- Conditioning on reaching n leaves the n-th tape fresh. -/
theorem fresh_map (μ : Measure Ω) [IsProbabilityMeasure μ] (hE : MeasurableSet E) (n : ℕ) :
    ((stream μ).restrict (reach E n)).map (fun t => t n) = (μ Eᶜ)^n • μ := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply n) hs,
    Measure.restrict_apply (measurable_pi_apply n hs),smul_apply,smul_eq_mul]
  let B : ℕ → Set Ω := fun i => if i = n then s else Eᶜ
  have hb : ∀ i ∈ Finset.range (n+1), MeasurableSet (B i) := by
    intro i _
    by_cases h : i = n
    · simpa [B,h] using hs
    · simpa [B,h] using hE.compl
  have hset : ((fun t : ℕ → Ω => t n) ⁻¹' s ∩ reach E n) =
      (↑(Finset.range (n+1)) : Set ℕ).pi B := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, reach, Set.mem_ofPred_eq,
      Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨ht,hr⟩ i hi
      by_cases h : i = n
      · simpa [B,h] using ht
      · simpa [B,h] using hr i (by omega)
    · intro h
      exact ⟨by simpa [B] using h n (by omega),
        fun i hi => by simpa [B,ne_of_lt hi] using h i (by omega)⟩
  rw [hset, Measure.infinitePi_pi _ hb, Finset.prod_range_succ]
  have hp : (∏ i ∈ Finset.range n, μ (B i)) = ∏ _i ∈ Finset.range n, μ Eᶜ :=
    Finset.prod_congr rfl fun i hi => by simp [B,ne_of_lt (Finset.mem_range.mp hi)]
  rw [hp]
  simp [B]

omit [MeasurableSpace Ω] in
theorem exists_stop (E : Set Ω) (t : ℕ → Ω) : ∃ n, t n ∈ E ∨ t ∉ stops E := by
  by_cases h : t ∈ stops E
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  · exact ⟨0,Or.inr h⟩

open Classical in
def index (E : Set Ω) (t : ℕ → Ω) : ℕ := Nat.find (exists_stop E t)

def report (E : Set Ω) (out : Ω → Z) (t : ℕ → Ω) := out (t (index E t))
def count (E : Set Ω) (c : Ω → ℕ) (t : ℕ → Ω) := ∑ i ∈ Finset.range (index E t + 1), c (t i)

theorem index_measurable (hE : MeasurableSet E) : Measurable (index E) := by
  classical
  exact measurable_find (exists_stop E) fun n =>
    (measurable_pi_apply n hE).union (stops_measurable hE).compl

theorem report_measurable (hE : MeasurableSet E) (ho : Measurable out) :
    Measurable (report E out) := by
  have hm : Measurable fun p : (ℕ → Ω) × ℕ => out (p.1 p.2) :=
    measurable_from_prod_countable_left fun n => ho.comp (measurable_pi_apply n)
  exact hm.comp (measurable_id.prodMk (index_measurable hE))

theorem count_measurable (hE : MeasurableSet E) {c : Ω → ℕ} (hc : Measurable c) :
    Measurable (count E c) := by
  have hm : Measurable fun p : (ℕ → Ω) × ℕ => ∑ i ∈ Finset.range (p.2+1), c (p.1 i) :=
    measurable_from_prod_countable_left fun n => by
      change Measurable fun t : ℕ → Ω => ∑ i ∈ Finset.range (n+1), c (t i)
      exact Finset.measurable_sum _ (f := fun i (t : ℕ → Ω) => c (t i))
        fun i _ => hc.comp (measurable_pi_apply i)
  exact hm.comp (measurable_id.prodMk (index_measurable hE))

omit [MeasurableSpace Ω] in
theorem hit_index {t : ℕ → Ω} (ht : t ∈ stops E) : t ∈ hit E (index E t) := by
  classical
  exact ⟨fun _ hi h => Nat.find_min (exists_stop E t) hi (Or.inl h),
    (Nat.find_spec (exists_stop E t)).resolve_right (not_not_intro ht)⟩

omit [MeasurableSpace Ω] in
theorem index_hit {t : ℕ → Ω} {n : ℕ} (ht : t ∈ hit E n) : index E t = n := by
  classical
  have hle := Nat.find_min' (exists_stop E t) (m := n) (Or.inl ht.2)
  exact le_antisymm hle (le_of_not_gt fun h => ht.1 _ h
    (hit_index (show t ∈ stops E from ⟨n,ht.2⟩)).2)

theorem fresh_event (μ : Measure Ω) [IsProbabilityMeasure μ] (hE : MeasurableSet E)
    {s : Set Ω} (hs : MeasurableSet s) (n : ℕ) :
    stream μ (hit E n ∩ (fun t => t n) ⁻¹' s) = (μ Eᶜ)^n * μ (s ∩ E) := by
  have h := congrArg (fun κ : Measure Ω => κ (s ∩ E)) (fresh_map μ hE n)
  have hm : Measurable (fun t : ℕ → Ω => t n) := measurable_pi_apply _
  simp only [Measure.map_apply hm (hs.inter hE),
    Measure.restrict_apply (hm (hs.inter hE)), smul_apply,
    smul_eq_mul] at h
  refine Eq.trans ?_ h
  congr 1
  ext t
  simp only [Set.mem_inter_iff,Set.mem_preimage,hit,Set.mem_ofPred_eq]
  tauto

theorem stopped_measure (μ : Measure Ω) [IsProbabilityMeasure μ] (hE : MeasurableSet E)
    {s : Set Ω} (hs : MeasurableSet s) :
    stream μ (stops E ∩ report E id ⁻¹' s) = (μ E)⁻¹ * μ (s ∩ E) := by
  let V : ℕ → Set (ℕ → Ω) := fun n => hit E n ∩ (fun t => t n) ⁻¹' s
  have he : stops E ∩ report E id ⁻¹' s = ⋃ n, V n := by
    ext t
    constructor
    · rintro ⟨ht,ho⟩
      exact Set.mem_iUnion.mpr ⟨index E t,hit_index ht,ho⟩
    · intro h
      obtain ⟨n,hn,hs'⟩ := Set.mem_iUnion.mp h
      exact ⟨⟨n,hn.2⟩,by change t (index E t) ∈ s; rw [index_hit hn]; exact hs'⟩
  have hd : Pairwise (Function.onFun Disjoint V) := by
    intro n m hnm
    exact Set.disjoint_left.mpr fun t hn hm => hnm ((index_hit hn.1).symm.trans (index_hit hm.1))
  rw [he,measure_iUnion hd (fun n =>
    (hit_measurable hE n).inter (measurable_pi_apply _ hs))]
  simp only [V, fresh_event μ hE hs,ENNReal.tsum_mul_right,ENNReal.tsum_geometric,
    prob_compl_eq_one_sub hE,ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

theorem stops_ae (μ : Measure Ω) [IsProbabilityMeasure μ] (hE : MeasurableSet E) (hp : μ E ≠ 0) :
    ∀ᵐ t ∂stream μ, t ∈ stops E := by
  have he := stopped_measure μ hE MeasurableSet.univ
  simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter,
    ENNReal.inv_mul_cancel hp (measure_ne_top _ _)] at he
  rw [ae_iff, show {t | t ∉ stops E} = (stops E)ᶜ from rfl,
    prob_compl_eq_one_sub (stops_measurable hE),he,tsub_self]

theorem report_law (μ : Measure Ω) [IsProbabilityMeasure μ] (hE : MeasurableSet E) (hp : μ E ≠ 0)
    (ho : Measurable out) :
    (stream μ).map (report E out) = (μ E)⁻¹ • (μ.restrict E).map out := by
  ext s hs
  rw [Measure.map_apply (report_measurable hE ho) hs,smul_apply,
    Measure.map_apply ho hs,Measure.restrict_apply (ho hs),smul_eq_mul,
    ← stopped_measure μ hE (ho hs)]
  apply measure_congr
  filter_upwards [stops_ae μ hE hp] with t ht
  exact ⟨fun h => ⟨ht,h⟩, fun h => h.2⟩

end Restart

end GaussianTilts.Allocation
