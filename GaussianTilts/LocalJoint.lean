module

public import GaussianTilts.LocalArc
public import GaussianTilts.LocalHyperbolic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The unconditioned joint Gaussian measure.
The measure identity is tested against arbitrary measurable functions of all retained
variables. Such functions may encode a radial restriction and any stopping kernel. -/

abbrev MatrixSample (d m : ℕ) := Columns (Fin m) (Space d)
abbrev columnLaw (d m : ℕ) := stdGaussian (MatrixSample d m)
abbrev Joint (d m : ℕ) (β : Type*) := Pair d × β × Signs m × MatrixSample d m

variable {d m : ℕ} {β : Type*} [MeasurableSpace β]
  {ν : Measure β} [IsProbabilityMeasure ν]

theorem swap_middle {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A} {ν : Measure B}
    {κ : Measure C} {P : Measure D} [SFinite μ] [SFinite ν] [SFinite κ] [SFinite P]
    {F : A × B × C × D → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ e, F (a,b,c,e) ∂P ∂κ ∂ν ∂μ) =
      ∫⁻ c, ∫⁻ a, ∫⁻ b, ∫⁻ e, F (a,b,c,e) ∂P ∂ν ∂μ ∂κ := by
  have h₁ (a : A) :
      (∫⁻ b, ∫⁻ c, ∫⁻ e, F (a,b,c,e) ∂P ∂κ ∂ν) =
      ∫⁻ c, ∫⁻ b, ∫⁻ e, F (a,b,c,e) ∂P ∂ν ∂κ := by
    apply lintegral_lintegral_swap
    apply Measurable.aemeasurable
    exact Measurable.lintegral_prod_right'
      (show Measurable (fun p : (B × C) × D => F (a,p.1.1,p.1.2,p.2)) by fun_prop)
  simp_rw [h₁]
  apply lintegral_lintegral_swap
  apply Measurable.aemeasurable
  exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
    (show Measurable (fun p : ((A × C) × B) × D => F (p.1.1.1,p.1.2,p.1.1.2,p.2)) by
      fun_prop))

/-- The forward transformation given the arc and signs. -/
def fresh (t : ℝ) (p : Pair d) (ε : Signs m) (G : MatrixSample d m) :=
  reconstruct (mode ε) G (speed t p)

/-- The reverse transformation given independent z and columns. -/
def recover (t : ℝ) (z : Space d) (ε : Signs m) (V : MatrixSample d m) :=
  rotate t (z, mix (mode ε) V)

theorem recover_position (t : ℝ) (z : Space d) (ε : Signs m) (V : MatrixSample d m) :
    position t (recover t z ε V) = z :=
  congrArg Prod.fst (rotate_inv t (z,mix (mode ε) V))

theorem recover_speed (t : ℝ) (z : Space d) (ε : Signs m) (V : MatrixSample d m) :
    speed t (recover t z ε V) = mix (mode ε) V :=
  congrArg Prod.snd (rotate_inv t (z,mix (mode ε) V))

theorem recover_fresh (hm : 0 < m) (t : ℝ) (p : Pair d) (ε : Signs m)
    (G : MatrixSample d m) : recover t (position t p) ε (fresh t p ε G) = p := by
  unfold recover fresh
  rw [mix_reconstruct (mode_unit hm ε)]
  exact rotate_inv t p

theorem fresh_measurable (t : ℝ) :
    Measurable (fun p : Pair d × Signs m × MatrixSample d m => fresh t p.1 p.2.1 p.2.2) := by
  have h : Measurable (fun q : (Pair d × MatrixSample d m) × Signs m =>
      fresh t q.1.1 q.2 q.1.2) := by
    refine measurable_from_prod_countable_left (fun ε => ?_)
    exact (continuous_reconstruct (E := Space d) (mode ε)).measurable.comp
      (f := fun x : Pair d × MatrixSample d m => (x.2,speed t x.1))
      (measurable_snd.prodMk ((speed_cont t).measurable.comp measurable_fst))
  exact h.comp (f := fun p : Pair d × Signs m × MatrixSample d m => ((p.1,p.2.2),p.2.1))
    ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)

theorem recover_measurable (t : ℝ) :
    Measurable (fun p : Space d × Signs m × MatrixSample d m =>
      recover t p.1 p.2.1 p.2.2) := by
  have h : Measurable (fun q : (Space d × MatrixSample d m) × Signs m =>
      recover t q.1.1 q.2 q.1.2) := by
    refine measurable_from_prod_countable_left (fun ε => ?_)
    exact (rotate_cont (d := d) t).measurable.comp
      (f := fun x : Space d × MatrixSample d m => (x.1,mix (mode ε) x.2))
      (measurable_fst.prodMk ((continuous_mix (mode ε)).measurable.comp measurable_snd))
  exact h.comp (f := fun p : Space d × Signs m × MatrixSample d m => ((p.1,p.2.2),p.2.1))
    ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)

def forwardBase (ν : Measure β) (t : ℝ) (F : Joint d m β → ℝ≥0∞) :=
  ∫⁻ p, ∫⁻ v, ∫⁻ ε, ∫⁻ G, F (p,v,ε,fresh t p ε G)
    ∂columnLaw d m ∂fair m ∂ν ∂pairLaw d

def reverseBase (ν : Measure β) (t : ℝ) (F : Joint d m β → ℝ≥0∞) :=
  ∫⁻ z, ∫⁻ v, ∫⁻ V, ∫⁻ ε, F (recover t z ε V,v,ε,V)
    ∂fair m ∂columnLaw d m ∂ν ∂gaussian d

theorem forwardBase_meas {F : Joint d m β → ℝ≥0∞} (hF : Measurable F) (t : ℝ) :
    Measurable (fun p => ∫⁻ v, ∫⁻ ε, ∫⁻ G, F (p,v,ε,fresh t p ε G)
      ∂columnLaw d m ∂fair m ∂ν) := by
  have h : Measurable (fun p : ((Pair d × β) × Signs m) × MatrixSample d m =>
      F (p.1.1.1,p.1.1.2,p.1.2,fresh t p.1.1.1 p.1.2 p.2)) := by
    have hm : Measurable (fun p : ((Pair d × β) × Signs m) × MatrixSample d m =>
        fresh t p.1.1.1 p.1.2 p.2) :=
      (fresh_measurable (d := d) (m := m) t).comp
        (f := fun p : ((Pair d × β) × Signs m) × MatrixSample d m => (p.1.1.1,p.1.2,p.2))
        (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact hF.comp (measurable_fst.fst.fst.prodMk
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk hm)))
  exact h.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'

theorem reverse_inner {F : Joint d m β → ℝ≥0∞} (hF : Measurable F) (hm : 0 < m)
    (t : ℝ) (z : Space d) (v : β) :
    (∫⁻ V, ∫⁻ ε, F (recover t z ε V,v,ε,V) ∂fair m ∂columnLaw d m) =
      ∫⁻ ε, ∫⁻ w, ∫⁻ G, F (rotate t (z,w), v, ε, reconstruct (mode ε) G w)
        ∂columnLaw d m ∂gaussian d ∂fair m := by
  have hR : Measurable (fun p : MatrixSample d m × Signs m => recover t z p.2 p.1) :=
    (recover_measurable (d := d) (m := m) t).comp
      (f := fun p : MatrixSample d m × Signs m => (z,p.2,p.1))
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  have h : Measurable (fun p : MatrixSample d m × Signs m =>
      F (recover t z p.2 p.1,v,p.2,p.1)) :=
    hF.comp (hR.prodMk (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  rw [lintegral_lintegral_swap (f := fun V ε => F (recover t z ε V,v,ε,V)) h.aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun ε => ?_)
  exact (lintegral_reconstruction (mode_unit hm ε)
    (F := fun p : Space d × MatrixSample d m => F (rotate t (z,p.1),v,ε,p.2))
    (hF.comp (((rotate_cont t).measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))).symm

set_option maxHeartbeats 500000 in
/-- Joint Gaussian disintegration including the endpoint, the latent base
variable, every sign, and every fresh column. -/
theorem joint_base (hm : 0 < m) (t : ℝ) {F : Joint d m β → ℝ≥0∞} (hF : Measurable F) :
    reverseBase ν t F = forwardBase ν t F := by
  let H := fun p : Pair d => ∫⁻ v, ∫⁻ ε, ∫⁻ G, F (p,v,ε,fresh t p ε G)
    ∂columnLaw d m ∂fair m ∂ν
  have hH : Measurable H := forwardBase_meas hF t
  change reverseBase ν t F = ∫⁻ p, H p ∂pairLaw d
  rw [← (rotation_law t).lintegral_comp hH,
    lintegral_prod (fun a => H (rotate t a)) (hH.comp (rotation_law t).measurable).aemeasurable]
  unfold reverseBase
  refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [H, Function.comp_apply]
  simp_rw [reverse_inner hF hm t z]
  have hG : Measurable (fun p : β × Signs m × Space d × MatrixSample d m =>
      F (rotate t (z,p.2.2.1),p.1,p.2.1,reconstruct (mode p.2.1) p.2.2.2 p.2.2.1)) := by
    have hW : Measurable (fun p : β × Signs m × Space d × MatrixSample d m =>
        reconstruct (mode p.2.1) p.2.2.2 p.2.2.1) := by
      have h : Measurable (fun q : (Space d × MatrixSample d m) × Signs m =>
          reconstruct (mode q.2) q.1.2 q.1.1) :=
        measurable_from_prod_countable_left fun ε =>
          (continuous_reconstruct (E := Space d) (mode ε)).measurable.comp
            (f := fun q : Space d × MatrixSample d m => (q.2,q.1))
            (measurable_snd.prodMk measurable_fst)
      exact h.comp (f := fun p : β × Signs m × Space d × MatrixSample d m => (p.2.2,p.2.1))
        (measurable_snd.snd.prodMk measurable_snd.fst)
    have hrot : Measurable (fun p : β × Signs m × Space d × MatrixSample d m =>
        rotate t (z,p.2.2.1)) :=
      (rotate_cont (d := d) t).measurable.comp
        (f := fun p : β × Signs m × Space d × MatrixSample d m => (z,p.2.2.1))
        (measurable_const.prodMk measurable_snd.snd.fst)
    exact hF.comp (hrot.prodMk (measurable_fst.prodMk (measurable_snd.fst.prodMk hW)))
  have hs (w : Space d) : speed t (rotate t (z,w)) = w :=
    congrArg Prod.snd (rotate_inv t (z,w))
  simp only [fresh, hs]
  exact swap_middle hG

end GaussianTilts.Local
