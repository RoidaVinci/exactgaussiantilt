module

public import GaussianTilts.Hidden
public import GaussianTilts.Normal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

variable {d : ℕ} {L h R a t : ℝ} {v x : Space d}

def unitDir (g : Space d) : Space d := ‖g‖⁻¹ • g

theorem unitDir_measurable : Measurable (unitDir (d := d)) := by
  unfold unitDir
  fun_prop

theorem norm_unitDir (hg : x ≠ 0) : ‖unitDir x‖ = 1 := by
  rw [unitDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

theorem norm_unitDir_ae (hd : 0 < d) :
    ∀ᵐ g ∂gaussian d, ‖unitDir g‖ = 1 := by
  let e : Space d := EuclideanSpace.single ⟨0, hd⟩ (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ∀ᵐ y ∂(gaussian d).map (project e), y ≠ 0 := by
    rw [project_map he]
    have : NullSingletonClass seedLaw := nullSingletonClass_gaussianReal one_ne_zero
    exact seedLaw.ae_ne 0
  rw [ae_map_iff (project_continuous e).aemeasurable (by measurability)] at hn
  filter_upwards [hn] with g hg
  exact norm_unitDir (fun hz => hg (by simp [project,hz]))

def cap (h R : ℝ) (v : Space d) : Set (Space d) :=
  {x | h < project v x ∧ ‖x‖ < R}

def hiddenCap (h R : ℝ) (g : Space d) := cap h R (unitDir g)

theorem cap_measurable (v : Space d) : MeasurableSet (cap h R v) :=
  (measurableSet_lt measurable_const (project_continuous v).measurable).inter
    (measurableSet_lt measurable_id.norm measurable_const)

theorem hiddenCap_measurable (d : ℕ) (h R : ℝ) :
    MeasurableSet {z : Space d × Space d | z.2 ∈ hiddenCap h R z.1} := by
  have hm : Measurable (fun z : Space d × Space d => project (unitDir z.1) z.2) :=
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd).measurable.comp
      ((unitDir_measurable.comp measurable_fst).prodMk measurable_snd)
  exact (measurableSet_lt measurable_const hm).inter
    (measurableSet_lt measurable_snd.norm measurable_const)

def capPotential (L h R : ℝ) (v : Space d) (x : Space d) :=
  L * min (max (project v x - h) 0) (max (R - ‖x‖) 0)

theorem cap_vanishes (hmiss : x ∉ cap h R v) : capPotential L h R v x = 0 := by
  unfold capPotential
  by_cases hh : h < project v x
  · have hr : R ≤ ‖x‖ := le_of_not_gt (fun hx => hmiss ⟨hh,hx⟩)
    rw [max_eq_right (sub_nonpos.mpr hr), min_eq_right (le_max_right _ _), mul_zero]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hh)), min_eq_left (le_max_right _ _),
      mul_zero]

theorem cap_lipschitz (hL : 0 ≤ L) (hv : ‖v‖ = 1) :
    IsInput L (capPotential L h R v) := by
  have hproj : LipschitzWith 1 (fun x => project v x - h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [hv, Real.dist_eq] using (project_lipschitz v).dist_le_mul x y
  have hr : LipschitzWith 1 (fun x : Space d => R - ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, NNReal.coe_one, one_mul, abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  have hm := (hproj.max_const 0).min (hr.max_const 0)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, capPotential, capPotential, ← mul_sub, abs_mul, abs_of_nonneg hL,
    Real.coe_toNNReal _ hL]
  apply mul_le_mul_of_nonneg_left _ hL
  simpa [Real.dist_eq] using hm.dist_le_mul x y

theorem project_dir (g x : Space d) :
    project (unitDir g) x = ‖g‖⁻¹ * project g x := by
  simp [project,unitDir,real_inner_smul_left]

theorem projected_hit {g x : Space d} (hh : 0 < h) (ht : 0 < t) (he : t*R ≤ h*‖g‖)
    (hx : x ∈ hiddenCap h R g) : t < project (unitDir x) g := by
  obtain ⟨hc,hr⟩ := hx
  rw [project_dir] at hc
  have hg : g ≠ 0 := by
    intro hz
    simp [hz] at hc
    linarith
  have hx0 : x ≠ 0 := by
    intro hz
    simp [hz,project] at hc
    linarith
  rw [project_dir, inv_mul_eq_div, lt_div_iff₀ (norm_pos_iff.mpr hx0)]
  rw [inv_mul_eq_div, lt_div_iff₀ (norm_pos_iff.mpr hg)] at hc
  rw [show project x g = project g x from real_inner_comm _ _]
  exact (mul_lt_mul_of_pos_left hr ht).trans_le (he.trans hc.le)

theorem cap_query_bound (hd : 0 < d) (hh : 0 < h) (ht : 0 < t) (ha : 0 < a)
    (he : t*R ≤ h*(Real.sqrt d - a)) (x : Space d) :
    (gaussian d) {g | x ∈ hiddenCap h R g} ≤
      ENNReal.ofReal (tail t + radialVariance / a^2) := by
  by_cases hx : x = 0
  · have he' : {g | x ∈ hiddenCap h R g} = ∅ := by
      ext g
      simp [hiddenCap,cap,project,hx,hh.not_gt]
    simp [he']
  let S := project (unitDir x) ⁻¹' Set.Ioi t
  let E := {g : Space d | a ≤ |‖g‖ - Real.sqrt d|}
  have hs : {g | x ∈ hiddenCap h R g} ⊆ S ∪ E := by
    intro g hg
    by_cases hE : g ∈ E
    · exact Or.inr hE
    have hng : |‖g‖ - Real.sqrt d| < a := not_le.mp hE
    exact Or.inl (projected_hit hh ht
      (he.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hng).1]) hh.le)) hg)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (add_nonneg (tail_pos _).le
    (div_nonneg radialVariance_nonneg (sq_nonneg _)))]
  refine (measureReal_mono hs).trans ((measureReal_union_le S E).trans ?_)
  exact add_le_add (project_real (norm_unitDir hx) measurableSet_Ioi).le (radial_tail hd ha)

end GaussianTilts
