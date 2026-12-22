module

public import GaussianTilts.LatencyHighProgram

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Search Lip Corrector Correction)
open Paper.Search (H base seed q)
open Bounded

namespace High
variable {d K : ℕ} {S : Search d} {f : E d → ℝ} {L B a c η C : ℝ}
    {A : Corrector d} {D : S.Law f L B a c K}

theorem split (D : S.Law f L B a c K)
    {g : Site d × ℝ → ℝ≥0∞} (hg : Measurable g) (T : Set ℝ) :
    (∫⁻ t in Prod.fst ⁻¹' T, g (index D t) ∂preLaw) =
      ∫⁻ u in T, ∫⁻ v, g (point D u,v) ∂seed ∂seed := by
  have he : (Prod.fst ⁻¹' T : Set Pre) = T ×ˢ (univ : Set ℝ) := by ext; simp
  rw [preLaw,he,← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ (show Measurable (fun t => g (index D t)) from
      hg.comp (index_m D)).aemeasurable]
  rfl

theorem cancels (R : Correction A D η C) (z : Site d) (hz : z ∈ Search.high L B f) :
    ENNReal.ofReal (exp (H f z) * q D.Y z) *
      (∫⁻ v, ENNReal.ofReal (R.value (z,v)) ∂seed) = xp (H f z) := by
  have hm : Measurable (fun v => R.value (z,v)) :=
    R.mv.comp (measurable_const.prodMk measurable_id)
  have hn (v : ℝ) : 0 ≤ R.value (z,v) := zero_le_one.trans (R.range z v).1
  have hi : Integrable (fun v => R.value (z,v)) seed := by
    refine Integrable.of_bound hm.aestronglyMeasurable 5 (Eventually.of_forall fun v => ?_)
    rw [norm_eq_abs,abs_of_nonneg (hn v)]
    exact (R.range z v).2
  obtain ⟨hq,hu⟩ := R.unbiased z hz
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),hu,
    ← ENNReal.ofReal_mul (mul_pos (exp_pos _) hq).le,mul_assoc,mul_div_cancel₀ _ hq.ne',mul_one]
  rfl

theorem accepted (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f)
    {T : Set (E d)} (hT : MeasurableSet T) :
    5 * law ((record R).event T) =
      ∫⁻ z in Search.high L B f ∩ Prod.fst ⁻¹' T, xp (H f z) ∂base d := by
  have he (t : Pre) (_ : t ∈ (basic R).ok) :
      R.value (index D t) ∈ Icc (0:ℝ) 5 :=
    ⟨zero_le_one.trans (R.range _ _).1,(R.range _ _).2⟩
  have hb := Attempt.thin_law (basic R) preLaw (R.mv.comp (index_m D))
    (by norm_num : (0:ℝ) < 5) he hT
  norm_num only [ENNReal.ofReal_ofNat] at hb
  refine hb.trans ?_
  let g := fun t => ENNReal.ofReal (R.value t)
  have hm : Measurable g := R.mv.ennreal_ofReal
  refine (split D hm (success D ∩ point D ⁻¹' (Prod.fst ⁻¹' T))).trans ?_
  refine (transfer D hL hf (measurable_fst hT)
    (F:=fun z => ∫⁻ u, g (z,u) ∂seed) hm.lintegral_prod_right').trans ?_
  exact setLIntegral_congr_fun ((high_m hL hf B).inter (measurable_fst hT))
    (fun z hz => cancels R z hz.1)

end High

end GaussianTilts.Latency
