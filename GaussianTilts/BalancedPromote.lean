module
public import GaussianTilts.BalancedSelect
public import GaussianTilts.BalancedRestored

@[expose] public section

/-! Exact size bias at a prescribed level. Nothing about the threshold or the later stopping decision is conditioned away. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

abbrev Start (d i : ℕ) := Forward d × Raw d i
abbrev Branch (d i : ℕ) := Start d i × unitInterval
abbrev startLaw (d i : ℕ) := (forwardLaw d).prod (seed d (halfCount fast i))
abbrev branchLaw (d i : ℕ) := (startLaw d i).prod (volume : Measure unitInterval)

def paid (f : E d → ℝ) (i : ℕ) (p : Start d i) : E (2 * halfCount fast i) :=
  raw f p.1.2 i p.2.1.1 p.2.2.1

theorem paid_meas (hf : Measurable f) (i : ℕ) : Measurable (paid f i) :=
  raw_meas hf i

def promote (f : E d → ℝ) (i : ℕ) (b : Bool) (p : Branch d i) : Scene d :=
  restored p.1.1 i (selectSign _ (tilt i b) (paid f i p.1) p.2) p.1.2

theorem promote_meas (hf : Measurable f) (i : ℕ) (b : Bool) :
    Measurable (promote f i b) := by
  let choose := fun p : Branch d i => selectSign (halfCount fast i) (tilt i b)
    (paid f i p.1) p.2
  have hm : Measurable choose := (selectSign_meas (halfCount fast i) (tilt i b)).comp
    (((paid_meas hf i).comp measurable_fst).prodMk measurable_snd)
  let markMap := fun p : Branch d i => (p.1.1,p.1.2,choose p)
  have hM : Measurable markMap := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk hm)
  change Measurable (rebuildScene i ∘ markMap)
  exact (rebuildScene_meas i).comp hM

theorem promote_entries (f : E d → ℝ) (i : ℕ) (b : Bool) (p : Branch d i) :
    entries f (promote f i b p) i = paid f i p.1 :=
  restored_entries _ _ _ _ _

theorem promote_density (hd : 0 < d) (hf : Measurable f) (i : ℕ) (b : Bool)
    {G : Scene d → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G (promote f i b p) ∂branchLaw d i) =
      ∫⁻ x, ENNReal.ofReal (weightAt f x i b) * G x ∂sceneLaw d := by
  let := forward_probability hd
  let g : Marked d i → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (likelihood x.2.2 (tilt i b) (paid f i (x.1,x.2.1))) * G (rebuildScene i x)
  have hg : Measurable g :=
    ((likelihood_map (halfCount_pos fast i) measurable_snd.snd
      ((paid_meas hf i).comp (measurable_fst.prodMk measurable_snd.fst)) _).ennreal_ofReal).mul
        (hG.comp (rebuildScene_meas i))
  have hm := measurePreserving_prodAssoc (forwardLaw d) (seed d (halfCount fast i))
    (fair (Pattern i))
  refine Eq.trans ?_ (weight_transport hd hf i b hG).symm
  refine Eq.trans ?_ (hm.lintegral_comp hg)
  refine (lintegral_prod (fun p => G (promote f i b p))
    (hG.comp (promote_meas hf i b)).aemeasurable).trans ?_
  refine Eq.trans ?_ (lintegral_prod (fun a => g (MeasurableEquiv.prodAssoc a))
    (hg.comp hm.measurable).aemeasurable).symm
  refine lintegral_congr fun p => ?_
  exact selectSign_law (tilt i b) (paid f i p) (fun ε => G (restored p.1 i ε p.2))

theorem weight_mass (hd : 0 < d) (hf : Measurable f) (i : ℕ) (b : Bool) :
    (∫⁻ x, ENNReal.ofReal (weightAt f x i b) ∂sceneLaw d) = 1 := by
  let := forward_probability hd
  simpa using (promote_density hd hf i b (G := fun _ => 1) measurable_const).symm

theorem weight_int (hd : 0 < d) (hf : Measurable f) (i : ℕ) (b : Bool) :
    Integrable (fun x => weightAt f x i b) (sceneLaw d) := by
  refine ⟨(weightAt_meas hf i b).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      (weightAt_pos f x i b).le)).mpr ?_⟩
  rw [weight_mass hd hf]
  exact ENNReal.one_lt_top

end GaussianTilts.Paper.Balanced.Wrapper
