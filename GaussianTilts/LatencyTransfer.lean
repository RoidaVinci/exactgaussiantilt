module

public import GaussianTilts.LatencyLow
public import GaussianTilts.Additional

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

def success (D : S.Law f L B a c K) := {u | (D.R u).2 = true}
def point (D : S.Law f L B a c K) (u : ℝ) := (D.R u).1

theorem success_m (D : S.Law f L B a c K) : MeasurableSet (success D) :=
  D.hmR.snd (measurableSet_singleton true)
theorem point_m (D : S.Law f L B a c K) : Measurable (point D) := D.hmR.fst

theorem q_m (D : S.Law f L B a c K) : Measurable (q D.Y) := by
  have h : MeasurableSet {p : Site d × ℝ | (D.Y p.1 p.2).2 = true} :=
    D.hmY.snd (measurableSet_singleton true)
  have a : Measurable (fun z => ∫⁻ t, flag ((D.Y z t).2 = true) ∂seed) :=
    (flag_m h).lintegral_prod_right'
  have b (z : Site d) : MeasurableSet {t | (D.Y z t).2 = true} :=
    h.preimage (measurable_const.prodMk measurable_id)
  simp_rw [flag_integral (b _)] at a
  exact a.ennreal_toReal

theorem in_high (D : S.Law f L B a c K) (hL : 0 ≤ L) (hf : Lip L f) :
    ∀ᵐ u ∂seed, u ∈ success D → point D u ∈ Search.high L B f := by
  have he := D.accepted _ (high_m hL hf B).compl
  rw [inter_compl_self,Measure.restrict_empty,lintegral_zero_measure] at he
  rw [ae_iff]
  simp only [not_imp]
  exact he

theorem transfer (D : S.Law f L B a c K) (hL : 0 ≤ L) (hf : Lip L f)
    {T : Set (Site d)} (hT : MeasurableSet T)
    {F : Site d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u in success D ∩ point D ⁻¹' T, F (point D u) ∂seed) =
      ∫⁻ z in Search.high L B f ∩ T, ENNReal.ofReal (exp (H f z) * q D.Y z) * F z ∂base d := by
  let φ := fun z => ENNReal.ofReal (exp (H f z) * q D.Y z)
  have hm : Measurable φ := ((H_m hL hf).exp.mul (q_m D)).ennreal_ofReal
  have h : (seed.restrict (success D ∩ point D ⁻¹' T)).map (point D) =
      ((base d).restrict (Search.high L B f ∩ T)).withDensity φ := by
    ext U hU
    rw [Measure.map_apply (point_m D) hU,Measure.restrict_apply (point_m D hU),
      withDensity_apply _ hU,Measure.restrict_restrict hU]
    rw [inter_comm (point D ⁻¹' U),inter_assoc,← preimage_inter,
      inter_comm U,inter_assoc]
    exact D.accepted _ (hT.inter hU)
  rw [← lintegral_map hF (point_m D),h,lintegral_withDensity_eq_lintegral_mul _ hm hF]
  rfl

theorem transfer_le (D : S.Law f L B a c K) (hL : 0 ≤ L) (hf : Lip L f)
    {F : Site d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u in success D, F (point D u) ∂seed) ≤
      ∫⁻ z in Search.high L B f, xp (H f z) * F z ∂base d := by
  have he := transfer D hL hf MeasurableSet.univ hF
  simp only [preimage_univ,inter_univ] at he
  rw [he]
  refine lintegral_mono fun z => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact mul_le_of_le_one_right (exp_pos _).le measureReal_le_one

end High

end GaussianTilts.Latency
