module

public import GaussianTilts.PoolBlockLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Finset

/-! Average a last-stage test over all finite permutations. Conditional
on the unordered scores this is deterministic. None of the permutations
requires further oracle calls. -/

namespace Sym
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {U : Type*} [MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}

def orbit (g : (ι → ℝ) → ℝ) (x : ι → ℝ) := 𝔼 τ : Equiv.Perm ι, g (x ∘ τ)

theorem orbit_m {s : U → ι → ℝ} {g : U → (ι → ℝ) → ℝ}
    (hs : Measurable s)
    (hg : ∀ u : U → ι → ℝ, Measurable u → Measurable (fun y => g y (u y))) :
    Measurable (fun y => orbit (g y) (s y)) :=
  Allocation.expect_measurable fun τ => hg _ (Measurable.of_eval fun i =>
    (measurable_pi_apply (τ i)).comp hs)

theorem orbit_invariant (g : (ι → ℝ) → ℝ) (x : ι → ℝ) (σ : Equiv.Perm ι) :
    orbit g (x ∘ σ) = orbit g x :=
  Fintype.expect_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)

theorem orbit_perm (g : (ι → ℝ) → ℝ) (x : ι → ℝ) (σ : Equiv.Perm ι) :
    orbit (fun y => g (y ∘ σ)) x = orbit g x :=
  Fintype.expect_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)

theorem orbit_avg [Nonempty κ] (g : (ι → ℝ) → ℝ) (x : ι → ℝ) (σ : κ → Equiv.Perm ι) :
    (𝔼 τ : Equiv.Perm ι, 𝔼 i, g ((x ∘ τ) ∘ σ i)) = orbit g x := by
  rw [expect_comm]
  exact (expect_congr rfl fun i _ => orbit_perm g x (σ i)).trans (Fintype.expect_const _)

theorem orbit_slot [Nonempty ι] (g : ℝ → ℝ) (x : ι → ℝ) (i : ι) :
    orbit (fun y => g (y i)) x = 𝔼 j, g (x j) := by
  have h (τ : Equiv.Perm ι) :
      (𝔼 j : ι, g (((x ∘ τ) ∘ Equiv.swap i j) i)) = 𝔼 j, g (x j) := by
    simp only [Function.comp_apply,Equiv.swap_apply_left]
    exact Fintype.expect_equiv τ _ _ (fun _ => rfl)
  rw [← orbit_avg _ _ (fun j => Equiv.swap i j)]
  exact (expect_congr rfl (fun τ _ => h τ)).trans (Fintype.expect_const _)

theorem orbit_integral (g : (ι → ℝ) → ℝ)
    (hg : Measurable (fun t : ι → Ω => g (f ∘ t)))
    (hi : Integrable (fun t : ι → Ω => g (f ∘ t)) (Measure.pi (fun _ => μ))) :
    (∫ t : ι → Ω, orbit g (f ∘ t) ∂Measure.pi (fun _ => μ)) =
      ∫ t : ι → Ω, g (f ∘ t) ∂Measure.pi (fun _ => μ) := by
  unfold orbit
  rw [Allocation.integral_expect (f:=fun τ : Equiv.Perm ι => fun t => g ((f ∘ t) ∘ τ))]
  · exact (expect_congr rfl (fun τ _ =>
      Allocation.reindex_integral (Allocation.reindex μ τ) hg)).trans (Fintype.expect_const _)
  · exact fun τ => ((Allocation.reindex μ τ).integrable_comp hg.aestronglyMeasurable).mpr hi

omit [Fintype ι] in
/-- Any ordered pair of distinct slots can be put at the front. -/
theorem pair_permute {i j : ι} (h : i ≠ j) {u v : ι} (h' : u ≠ v) :
    ∃ τ : Equiv.Perm ι, τ i = u ∧ τ j = v := by
  let e := Equiv.swap i u
  have hi : e i = u := Equiv.swap_apply_left _ _
  have hj : u ≠ e j := hi ▸ e.injective.ne h
  refine ⟨e.trans (Equiv.swap (e j) v),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,hi]
  exact Equiv.swap_apply_of_ne_of_ne hj h'

theorem orbit_pair {i j : ι} (h : i ≠ j) {u v : ι} (h' : u ≠ v)
    (g : ℝ → ℝ → ℝ) (x : ι → ℝ) :
    orbit (fun y => g (y u) (y v)) x = orbit (fun y => g (y i) (y j)) x := by
  obtain ⟨τ,hi,hj⟩ := pair_permute h h'
  have he := orbit_perm (fun y => g (y i) (y j)) x τ
  simpa only [Function.comp_apply,hi,hj] using he

end Sym

end GaussianTilts.Paper.Balanced.Wrapper
