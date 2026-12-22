module

public import GaussianTilts.LocalHilbert

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Exact Gaussian disintegration at a prescribed unit linear statistic.
The first argument G of reconstruct is a fresh standard Gaussian. -/
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Columns (ι E : Type*) := PiLp 2 (fun _ : ι => E)

def mix (a : ι → ℝ) (G : Columns ι E) := ∑ i, a i • G i
def insertMode (a : ι → ℝ) (w : E) : Columns ι E := WithLp.toLp 2 (fun i => a i • w)
def residual (a : ι → ℝ) (G : Columns ι E) := G - insertMode a (mix a G)
def reconstruct (a : ι → ℝ) (G : Columns ι E) (w : E) := residual a G + insertMode a w

variable {a : ι → ℝ}

theorem mix_add (a : ι → ℝ) (G V : Columns ι E) : mix a (G+V) = mix a G + mix a V := by
  simp [mix, smul_add, Finset.sum_add_distrib]

theorem mix_sub (a : ι → ℝ) (G V : Columns ι E) : mix a (G-V) = mix a G - mix a V := by
  simp [mix, smul_sub, Finset.sum_sub_distrib]

theorem mix_smul (a : ι → ℝ) (s : ℝ) (G : Columns ι E) : mix a (s • G) = s • mix a G := by
  simp only [mix, PiLp.smul_apply, smul_smul, mul_comm _ s, Finset.smul_sum]

omit [Fintype ι] in
theorem insertMode_add (a : ι → ℝ) (w z : E) :
    insertMode a (w+z) = insertMode a w + insertMode a z := by
  ext i
  simp [insertMode, smul_add]

omit [Fintype ι] in
theorem insertMode_sub (a : ι → ℝ) (w z : E) :
    insertMode a (w-z) = insertMode a w - insertMode a z := by
  ext i
  simp [insertMode, smul_sub]

omit [Fintype ι] in
theorem insertMode_smul (a : ι → ℝ) (s : ℝ) (w : E) :
    insertMode a (s • w) = s • insertMode a w := by
  ext i
  simp [insertMode, smul_smul, mul_comm s]

theorem mix_insertMode (ha : ∑ i, (a i)^2 = 1) (w : E) : mix a (insertMode a w) = w := by
  simp only [mix, insertMode, PiLp.toLp_apply, smul_smul, ← sq, ← Finset.sum_smul, ha, one_smul]

theorem mix_residual (ha : ∑ i, (a i)^2 = 1) (G : Columns ι E) :
    mix a (residual a G) = 0 := by
  rw [residual, mix_sub, mix_insertMode ha, sub_self]

theorem mix_reconstruct (ha : ∑ i, (a i)^2 = 1) (G : Columns ι E) (w : E) :
    mix a (reconstruct a G w) = w := by
  rw [reconstruct, mix_add, mix_residual ha, mix_insertMode ha, zero_add]

theorem reconstruct_component (a : ι → ℝ) (G : Columns ι E) (w : E) (i : ι) :
    reconstruct a G w i = G i - a i • (∑ j, a j • G j) + a i • w := by
  simp [reconstruct, residual, insertMode, mix]

theorem mix_adjoint (a : ι → ℝ) (G : Columns ι E) (w : E) :
    ⟪G,insertMode a w⟫ = ⟪mix a G,w⟫ := by
  simp only [mix, insertMode, PiLp.inner_apply, sum_inner,
    real_inner_smul_left, real_inner_smul_right]

theorem insertMode_sq (ha : ∑ i, (a i)^2 = 1) (w : E) :
    ‖insertMode a w‖^2 = ‖w‖^2 := by
  rw [← real_inner_self_eq_norm_sq, mix_adjoint, mix_insertMode ha, real_inner_self_eq_norm_sq]

theorem residual_sq (ha : ∑ i, (a i)^2 = 1) (G : Columns ι E) :
    ‖residual a G‖^2 = ‖G‖^2 - ‖mix a G‖^2 := by
  rw [residual, norm_sub_sq_real, mix_adjoint, real_inner_self_eq_norm_sq, insertMode_sq ha]
  ring

theorem residual_contraction (ha : ∑ i, (a i)^2 = 1) :
    LipschitzWith 1 (residual (E := E) a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
    show residual a x - residual a y = residual a (x-y) by
      simp only [residual, mix_sub, insertMode_sub]
      abel]
  exact le_of_sq_le_sq (by rw [residual_sq ha]; exact sub_le_self _ (sq_nonneg _)) (norm_nonneg _)

theorem reconstruction_contraction (ha : ∑ i, (a i)^2 = 1) (w : E) :
    LipschitzWith 1 (fun G => reconstruct a G w) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [reconstruct, dist_add_right] using (residual_contraction ha).dist_le_mul x y

def modeSwap (a : ι → ℝ) (p : Columns ι E × E) := (reconstruct a p.1 p.2, mix a p.1)

theorem modeSwap_add (a : ι → ℝ) (p q : Columns ι E × E) :
    modeSwap a (p+q) = modeSwap a p + modeSwap a q := by
  simp only [modeSwap, Prod.fst_add, Prod.snd_add, reconstruct, residual, mix_add,
    insertMode_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
  abel

theorem modeSwap_smul (a : ι → ℝ) (s : ℝ) (p : Columns ι E × E) :
    modeSwap a (s • p) = s • modeSwap a p := by
  simp [modeSwap, reconstruct, residual, mix_smul, insertMode_smul, smul_add, smul_sub]

theorem modeSwap_sq (ha : ∑ i, (a i)^2 = 1) (p : Columns ι E × E) :
    ‖(modeSwap a p).1‖^2 + ‖(modeSwap a p).2‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
  simp only [modeSwap, reconstruct]
  rw [norm_add_sq_real, residual_sq ha, mix_adjoint, mix_residual ha, inner_zero_left,
    insertMode_sq ha]
  ring

theorem modeSwap_inv (ha : ∑ i, (a i)^2 = 1) : Function.Involutive (modeSwap (E := E) a) := by
  intro p
  change (reconstruct a (reconstruct a p.1 p.2) (mix a p.1), mix a (reconstruct a p.1 p.2)) = p
  rw [mix_reconstruct ha, reconstruct, residual, mix_reconstruct ha, reconstruct,
    add_sub_cancel_right, residual, sub_add_cancel, Prod.mk.eta]

@[fun_prop] theorem continuous_mix (a : ι → ℝ) : Continuous (mix (E := E) a) := by
  unfold mix
  fun_prop

omit [Fintype ι] in
@[fun_prop] theorem continuous_insertMode (a : ι → ℝ) :
    Continuous (insertMode (E := E) a) := by
  unfold insertMode
  exact (PiLp.continuous_toLp _ _).comp (continuous_pi (fun i => by fun_prop))

@[fun_prop] theorem continuous_reconstruct (a : ι → ℝ) :
    Continuous (fun p : Columns ι E × E => reconstruct a p.1 p.2) := by
  unfold reconstruct residual
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem modeSwap_law (ha : ∑ i, (a i)^2 = 1) :
    MeasurePreserving (modeSwap (E := E) a)
      ((stdGaussian (Columns ι E)).prod (stdGaussian E))
      ((stdGaussian (Columns ι E)).prod (stdGaussian E)) :=
  orthogonal_involution (modeSwap_add a) (modeSwap_smul a) (modeSwap_sq ha) (modeSwap_inv ha)

theorem mix_law (ha : ∑ i, (a i)^2 = 1) :
    MeasurePreserving (mix a) (stdGaussian (Columns ι E)) (stdGaussian E) := by
  have ht : MeasurePreserving (fun p : Columns ι E × E => mix a p.1)
      ((stdGaussian (Columns ι E)).prod (stdGaussian E)) (stdGaussian E) :=
    measurePreserving_snd.comp (modeSwap_law ha)
  refine ⟨(continuous_mix a).measurable, ?_⟩
  have he := ht.map_eq
  change Measure.map (mix a ∘ Prod.fst) _ = _ at he
  rw [← Measure.map_map (continuous_mix a).measurable measurable_fst,
    measurePreserving_fst.map_eq] at he
  exact he

/-- The joint distribution of (w, V) with V reconstructed using independent G
equals that of the signed projection and the original Gaussian columns. -/
theorem reconstruction_law (ha : ∑ i, (a i)^2 = 1) :
    ((stdGaussian (Columns ι E)).prod (stdGaussian E)).map
      (fun p => (p.2,reconstruct a p.1 p.2)) =
    (stdGaussian (Columns ι E)).map (fun V => (mix a V,V)) := by
  let out := fun p : Columns ι E × E => (mix a p.1,p.1)
  have hm : Measurable out :=
    ((continuous_mix a).measurable.comp measurable_fst).prodMk measurable_fst
  have he : (fun p : Columns ι E × E => (p.2,reconstruct a p.1 p.2)) = out ∘ modeSwap a := by
    ext1 p
    simp only [Function.comp_apply, modeSwap, out, mix_reconstruct ha]
  rw [he, ← Measure.map_map hm (modeSwap_law ha).measurable, (modeSwap_law ha).map_eq]
  change Measure.map ((fun V => (mix a V, V)) ∘ Prod.fst) _ = _
  have hV : Measurable (fun V : Columns ι E => (mix a V,V)) :=
    (continuous_mix a).measurable.prodMk measurable_id
  rw [← Measure.map_map hV measurable_fst,
    measurePreserving_fst.map_eq]

theorem lintegral_reconstruction (ha : ∑ i, (a i)^2 = 1)
    {F : E × Columns ι E → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ w, ∫⁻ G, F (w, reconstruct a G w) ∂stdGaussian (Columns ι E) ∂stdGaussian E) =
      ∫⁻ V, F (mix a V,V) ∂stdGaussian (Columns ι E) := by
  have hf := measurable_snd.prodMk (continuous_reconstruct (E := E) a).measurable
  have hV : Measurable (fun V : Columns ι E => (mix a V,V)) :=
    (continuous_mix a).measurable.prodMk measurable_id
  calc
    _ = ∫⁻ p, F (p.2, reconstruct a p.1 p.2) ∂(stdGaussian (Columns ι E)).prod (stdGaussian E) :=
      (lintegral_prod_symm' _ (hm.comp hf)).symm
    _ = _ := by rw [← lintegral_map hm hf, reconstruction_law ha, lintegral_map hm hV]

end GaussianTilts.Local
