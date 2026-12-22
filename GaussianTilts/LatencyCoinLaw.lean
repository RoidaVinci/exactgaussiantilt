module

public import GaussianTilts.LatencyCoinStop
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Coin

open Paper.BlockCoin

abbrev tosses (μ : Measure Bool) [IsProbabilityMeasure μ] :=
  Measure.infinitePi (fun _ : ℕ => μ)

theorem tail_measurable : Measurable tail :=
  Measurable.of_eval fun i => measurable_pi_apply (i+1)

variable (μ : Measure Bool) [IsProbabilityMeasure μ]

theorem head_indep_tail : IndepFun (fun x => x 0) tail (tosses μ) := by
  have h : iIndepFun (fun (i : ℕ) (x : Tape) => x i) (tosses μ) :=
    iIndepFun_infinitePi (X := fun _ u => u) fun _ => measurable_id
  have hs := h.indepFun_set {0} (Ioi 0)
    (Set.disjoint_left.mpr (by simp)) fun i => measurable_pi_apply i
  exact hs.comp (φ := fun x => x ⟨0,rfl⟩)
    (ψ := fun x (i : ℕ) => x ⟨i+1,by simp⟩)
    (measurable_pi_apply (X := fun _ => Bool) (⟨0,rfl⟩ : (↑({0}:Set ℕ))))
    (Measurable.of_eval fun i => measurable_pi_apply (X := fun _ => Bool) (⟨i+1,by simp⟩ : (↑(Ioi (0:ℕ)))))

theorem head_tail (b : Bool) {S : Set Tape} (hS : MeasurableSet S) :
    (tosses μ).real ({x | x 0 = b} ∩ tail ⁻¹' S) = μ.real {b} * (tosses μ).real S := by
  have hm : (tosses μ).map tail = tosses μ :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) Nat.succ_injective
  have h := (head_indep_tail μ).measure_inter_preimage_eq_mul {b} S
    (measurableSet_singleton _) hS
  have h1 : (tosses μ) ((fun x => x 0) ⁻¹' {b}) = μ {b} := by
    rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
    exact congrArg (fun ν : Measure Bool => ν {b}) (Measure.infinitePi_map_eval _ _)
  have h2 : (tosses μ) (tail ⁻¹' S) = (tosses μ) S := by
    rw [← Measure.map_apply tail_measurable hS,hm]
  rw [h1,h2] at h
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

theorem split {S T U : Set Tape}
    (ht : MeasurableSet T) (hu : MeasurableSet U)
    (h0 : ∀ x, x 0 = false → (x ∈ S ↔ tail x ∈ T))
    (h1 : ∀ x, x 0 = true → (x ∈ S ↔ tail x ∈ U)) :
    (tosses μ).real S = (1 - μ.real {true}) * (tosses μ).real T +
      μ.real {true} * (tosses μ).real U := by
  have he : S = ({x | x 0 = false} ∩ tail ⁻¹' T) ∪ ({x | x 0 = true} ∩ tail ⁻¹' U) := by
    ext x
    cases h : x 0 with
    | false => simpa [h] using h0 x h
    | true => simpa [h] using h1 x h
  have hd : Disjoint ({x : Tape | x 0 = false} ∩ tail ⁻¹' T)
      ({x : Tape | x 0 = true} ∩ tail ⁻¹' U) :=
    Set.disjoint_left.mpr fun _ hx hy => Bool.false_ne_true (hx.1.symm.trans hy.1)
  have hm : MeasurableSet ({x : Tape | x 0 = true} ∩ tail ⁻¹' U) :=
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter (hu.preimage tail_measurable)
  rw [he,measureReal_union hd hm,head_tail μ false ht,head_tail μ true hu,
    show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp,
    probReal_compl_eq_one_sub (measurableSet_singleton _)]

def B (n u m : ℕ) := (tosses μ).real (finish n u m)
def E (n u m : ℕ) := (tosses μ).real (escape n u m)

theorem B_zero_step (n u : ℕ) : B μ n (u+1) 0 = (1-μ.real {true}) * B μ n u 0 := by
  have h := split μ (S := finish n (u+1) 0) (finish_measurable n u 0)
    MeasurableSet.empty (fun _ hx => finish_false hx _ _ _)
    (fun _ hx => iff_of_false (finish_true_zero hx _ _) (notMem_empty _))
  simpa [B] using h

theorem B_step (n u m : ℕ) :
    B μ n (u+1) (m+1) = (1-μ.real {true}) * B μ n u (m+1) + μ.real {true} * B μ n (u+n) m :=
  split μ (finish_measurable _ _ _) (finish_measurable _ _ _)
    (fun _ hx => finish_false hx _ _ _) (fun _ hx => finish_true hx _ _ _)

theorem E_step (n u m : ℕ) :
    E μ n (u+1) m = (1-μ.real {true}) * E μ n u m + μ.real {true} * B μ n u m :=
  split μ (escape_measurable _ _ _) (finish_measurable _ _ _)
    (fun _ hx => escape_false hx _ _ _) (fun _ hx => escape_true hx _ _ _)

end GaussianTilts.Latency.Coin
