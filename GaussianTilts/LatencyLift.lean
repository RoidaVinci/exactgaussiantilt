module

public import GaussianTilts.LatencyAccept

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Local (Signs fair mix reconstruct)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g H : E → ℝ}

def proposed (l : Lot) (i : Fin l.N) (g : E → ℝ) (V : Cloud l E) (u : ℝ) :=
  mix (mode l i (tilted l (queries l i g V) u)) V

def award (l : Lot) (i : Fin l.N) (g H : E → ℝ) (V : Cloud l E) (u : ℝ) (b : unitInterval) :=
  take l (H (proposed l i g V u)) (tilted l (queries l i g V) u) (queries l i g V) b

def weight (l : Lot) (i : Fin l.N) (g : E → ℝ) (z : E) :=
  ∫⁻ s, ∫⁻ V, flag (accepts l s (replies l i g z s V))
    ∂stdGaussian (Cloud l E) ∂fair l.m

attribute [local irreducible] mode replies ratio queries
set_option maxHeartbeats 550000 in
theorem weight_m (l : Lot) (i : Fin l.N) (hg : Measurable g) :
    Measurable (weight l i g) := by
  have m₁ : Measurable (fun p : (E × Signs l.m) × Cloud l E =>
      ((i,p.1.2),(p.2,p.1.1))) :=
    (measurable_const.prodMk measurable_fst.snd).prodMk (measurable_snd.prodMk measurable_fst.fst)
  have hm := (replies_m l hg).comp m₁
  have hp := (ratio_m l).comp (measurable_fst.snd.prodMk hm)
  have hf : Measurable (fun p : (E × Signs l.m) × Cloud l E =>
      flag (accepts l p.1.2 (replies l i g p.1.1 p.1.2 p.2))) :=
    flag_m (measurableSet_le measurable_const hp)
  exact hf.lintegral_prod_right'.lintegral_prod_right'

/-- Change variables separately for each sign pattern. -/
theorem lift_swap (l : Lot) (i : Fin l.N) (F : Signs l.m → E × Cloud l E → ℝ≥0∞)
    (hF : ∀ s, Measurable (F s)) :
    (∫⁻ V, ∫⁻ s, F s (mix (mode l i s) V,V) ∂fair l.m ∂stdGaussian (Cloud l E)) =
      ∫⁻ z, ∫⁻ s, ∫⁻ V, F s (z,reconstruct (mode l i s) V z) ∂stdGaussian (Cloud l E)
        ∂fair l.m ∂stdGaussian E := by
  have a : Measurable (fun p : Cloud l E × Signs l.m =>
      F p.2 (mix (mode l i p.2) p.1,p.1)) :=
    measurable_from_prod_countable_left fun s =>
      (hF s).comp ((Local.continuous_mix (mode l i s)).measurable.prodMk measurable_id)
  have b : Measurable (fun p : E × Signs l.m =>
      ∫⁻ V, F p.2 (p.1,reconstruct (mode l i p.2) V p.1) ∂stdGaussian (Cloud l E)) := by
    refine measurable_from_prod_countable_left fun s => ?_
    have u : Measurable (fun p : E × Cloud l E =>
        F s (p.1,reconstruct (mode l i s) p.2 p.1)) :=
      (hF s).comp (measurable_fst.prodMk
        ((Local.continuous_reconstruct (mode l i s)).measurable.comp measurable_swap))
    exact u.lintegral_prod_right'
  rw [lintegral_lintegral_swap a.aemeasurable,lintegral_lintegral_swap (f := fun z s => ∫⁻ V, F s (z,reconstruct (mode l i s) V z) ∂stdGaussian (Cloud l E)) b.aemeasurable]
  exact lintegral_congr fun s => (Local.lintegral_reconstruction (mode_unit l i s) (hF s)).symm

theorem lift_exact (l : Lot) (i : Fin l.N) (hg : Measurable g) (hH : Measurable H)
    (D : E → Prop) (hD : MeasurableSet {z | D z}) (hcap : ∀ z, D z → H z ≤ l.k) :
    ENNReal.ofReal l.offer *
      (∫⁻ V, ∫⁻ u, ∫⁻ b, flag (D (proposed l i g V u) ∧ award l i g H V u b)
        ∂volume ∂seedLaw ∂stdGaussian (Cloud l E)) =
    ∫⁻ z, flag (D z) * ENNReal.ofReal (exp (H z)) * weight l i g z ∂stdGaussian E := by
  let F := fun (s : Signs l.m) (p : E × Cloud l E) =>
    flag (D p.1) * ENNReal.ofReal (exp (H p.1)) * flag (accepts l s (queries l i g p.2))
  have hm (s : Signs l.m) : Measurable (F s) := by
    have hr : Measurable (fun p : E × Cloud l E => ratio l s (queries l i g p.2)) :=
      (ratio_m l).comp (measurable_const.prodMk ((queries_m l i hg).comp measurable_snd))
    exact (((flag_m hD).comp measurable_fst).mul
      (hH.exp.ennreal_ofReal.comp measurable_fst)).mul (flag_m (measurableSet_le measurable_const hr))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine Eq.trans (b := ∫⁻ V, ∫⁻ s, F s (mix (mode l i s) V,V) ∂fair l.m
    ∂stdGaussian (Cloud l E)) ?_ ?_
  · refine lintegral_congr fun V => ?_
    exact exact_tilt l (queries l i g V) (fun s => H (mix (mode l i s) V))
      (fun s => D (mix (mode l i s) V)) (fun s => hcap _)
  rw [lift_swap l i F hm]
  refine lintegral_congr fun z => ?_
  have hf : flag (D z) * ENNReal.ofReal (exp (H z)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_of_lt ((flag_le _).trans_lt ENNReal.one_lt_top)) ENNReal.ofReal_ne_top
  unfold F weight replies
  simp_rw [lintegral_const_mul' _ _ hf]

end GaussianTilts.Latency
