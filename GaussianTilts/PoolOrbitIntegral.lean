module

public import GaussianTilts.PoolDensity
public import GaussianTilts.PoolTelescoping

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Plan
variable {p : Plan} {j : ℕ} {T : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

namespace Valid

def paid (hp : p.Valid) (T : ℝ) (j : ℕ) (x : p.Scores j) :=
  hp.available T j x * hp.finish T j x

theorem paid_m (hp : p.Valid) {U : Type*} [MeasurableSpace U]
    {t : U → ℝ} {s : U → p.Scores j} (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun u => hp.paid (t u) j (s u)) :=
  (hp.available_m ht hs).mul (hp.finish_m ht hs)

theorem paid_bounds (hp : p.Valid) (hT : 0 < T) {x : p.Scores j} (hx : ∀ i, 0 < x i) :
    0 ≤ hp.paid T j x ∧ hp.paid T j x ≤ x (hp.first j) := by
  have hf := (hp.finish_valid hT hx).1
  have hk := p.keep_valid j hT (hx (hp.first j)) (hx (hp.partner j))
  have hn := (hx (hp.first j)).le
  have ha := mul_nonneg hn hk.1
  exact ⟨mul_nonneg ha hf.1,(mul_le_of_le_one_right ha hf.2).trans
    (mul_le_of_le_one_right hn hk.2)⟩

theorem paid_integrable (hp : p.Valid) (g : Good μ X T) (j : ℕ) :
    Integrable (fun t => hp.paid T j (p.sample j X t)) (p.law j μ) := by
  have hi := integrable_comp_eval (μ:=fun _ : p.Slot j => μ) (i:=hp.first j) g.int
  refine hi.mono' (hp.paid_m measurable_const (p.sample_m j g.ms)).aestronglyMeasurable ?_
  filter_upwards with t
  have h := hp.paid_bounds g.t (x:=p.sample j X t) (fun _ => g.pos _)
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem paid_orbit (hp : p.Valid) (hT : 0 < T) {x : p.Scores j} (hx : ∀ i, 0 < x i) :
    p.W j * Sym.orbit (hp.paid T j) x = T * Sym.orbit (p.gain T j) x := by
  have he : Sym.orbit (hp.paid T j) x = hp.density T j x * hp.finish T j x := by
    unfold density Sym.orbit paid
    simp_rw [finish_invariant]
    exact (Finset.expect_mul _ _ _).symm
  rw [he,← mul_assoc]
  exact (hp.finish_valid hT hx).2

theorem paid_mean (hp : p.Valid) (g : Good μ X T) (j : ℕ) :
    p.W j * (∫ t, hp.paid T j (p.sample j X t) ∂p.law j μ) =
    T * p.amount μ X T j := by
  have hm := p.sample_m j g.ms
  have he : (∫ t : p.Slot j → Ω, Sym.orbit (hp.paid T j) (X ∘ t) ∂p.law j μ) =
      ∫ t, hp.paid T j (p.sample j X t) ∂p.law j μ :=
    Sym.orbit_integral _ (hp.paid_m measurable_const hm) (hp.paid_integrable g j)
  have he' : (∫ t : p.Slot j → Ω, Sym.orbit (p.gain T j) (X ∘ t) ∂p.law j μ) =
      p.amount μ X T j :=
    Sym.orbit_integral _ (gain_m measurable_const hm) (gain_int hp T j g.ms)
  rw [← he,← he',← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => hp.paid_orbit g.t (fun _ => g.pos _))

theorem paid_integral (hp : p.Valid) (g : Good μ X T) (j : ℕ) :
    ENNReal.ofReal (p.W j) * (∫⁻ t, ENNReal.ofReal (hp.paid T j (p.sample j X t)) ∂p.law j μ) =
    ENNReal.ofReal T * ENNReal.ofReal (p.amount μ X T j) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hp.paid_integrable g j)
    (Eventually.of_forall fun _ => (hp.paid_bounds g.t (fun _ => g.pos _)).1),
    ← ENNReal.ofReal_mul (hp.pos j).le,hp.paid_mean g,ENNReal.ofReal_mul g.t.le]

end Valid
end Plan

end GaussianTilts.Paper.Balanced.Wrapper
