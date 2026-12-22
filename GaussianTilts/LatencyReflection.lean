module

public import GaussianTilts.LatencyCoarse
public import GaussianTilts.LatencySlice
public import GaussianTilts.LocalRows

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open scoped RealInnerProductSpace

def across (j : ℕ) := √((1+corr j)/2)
def side (j : ℕ) := √((1-corr j)/2)

theorem across_sq (j : ℕ) : across j ^ 2 = (1+corr j)/2 :=
  sq_sqrt (by linarith [corr_nonneg j])
theorem side_sq (j : ℕ) : side j ^ 2 = (1-corr j)/2 :=
  sq_sqrt (by linarith [corr_lt j])
theorem total (j : ℕ) : across j ^ 2 + side j ^ 2 = 1 := by
  rw [across_sq,side_sq]; ring
theorem noise_eq (j : ℕ) : noise (corr j) = 2 * across j * side j := by
  have h : (2 * across j * side j)^2 = 1 - corr j ^ 2 := by
    rw [mul_pow,mul_pow,across_sq,side_sq]
    ring
  rw [noise, ← h, sqrt_sq (by unfold across side; positivity)]
theorem side_le (j : ℕ) : side j ≤ √(decay j) :=
  sqrt_le_sqrt (by unfold corr; linarith [decay_pos j])

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → ℝ}

def reflect (j : ℕ) (x : E × E) :=
  (across j • x.1 + side j • x.2, side j • x.1 - across j • x.2)

theorem reflection_inv (j : ℕ) : Function.Involutive (reflect (E:=E) j) := by
  intro p
  ext1 <;> simp only [reflect]
  · linear_combination (norm := module) (total j) • p.1
  · linear_combination (norm := module) (total j) • p.2

theorem reflect_sq (j : ℕ) (p : E × E) :
    ‖(reflect j p).1‖^2 + ‖(reflect j p).2‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
  simp only [reflect, norm_add_sq_real, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
  linear_combination (‖p.1‖^2 + ‖p.2‖^2) * (total j)

theorem reflected_point (j : ℕ) (x u : E) :
    smooth (corr j) (reflect j (x,u)).1 (reflect j (x,u)).2 =
      across j • x - side j • u := by
  simp only [smooth, noise_eq, reflect]
  linear_combination (norm := module) (2 * across j) • (side_sq j) • x -
    (2 * side j) • (across_sq j) • u

def jump (g : E → ℝ) (j : ℕ) (x u : E) :=
  g (across j • x + side j • u) - g (across j • x - side j • u)

theorem jump_lip (hg : LipschitzWith 1 g) (j : ℕ) (x u v : E) :
    dist (jump g j x u) (jump g j x v) ≤ 2*√(decay j) * dist u v := by
  unfold jump
  refine (dist_sub_sub_le _ _ _ _).trans ((add_le_add (hg.dist_le_mul _ _)
    (hg.dist_le_mul _ _)).trans ?_)
  rw [dist_add_left,dist_sub_left,NNReal.coe_one,one_mul,
    dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ side j from sqrt_nonneg _),dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_right (side_le j) (norm_nonneg (u-v))]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem reflect_law (j : ℕ) :
    MeasurePreserving (reflect (E:=E) j) ((stdGaussian E).prod (stdGaussian E))
      ((stdGaussian E).prod (stdGaussian E)) := by
  refine Local.orthogonal_involution ?_ ?_ (reflect_sq j) (reflection_inv j)
  · intro x y
    ext1 <;> simp only [reflect, Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  · intro s x
    ext1 <;> simp [reflect, smul_add, smul_sub, smul_smul, mul_comm s]

theorem jump_mean (hg : Measurable g) (j : ℕ) (x : E) :
    (∫ u, jump g j x u ∂stdGaussian E) = 0 := by
  have h : Measurable (jump g j x) := by unfold jump; fun_prop
  have he : (jump g j x) ∘ Neg.neg = -(jump g j x) := by
    ext u
    simp [jump,sub_eq_add_neg]
  have ha : (∫ u, (jump g j x ∘ Neg.neg) u ∂stdGaussian E) = ∫ u, jump g j x u ∂stdGaussian E := by
    simp only [Function.comp_apply]
    rw [← integral_map measurable_neg.aemeasurable h.aestronglyMeasurable,
      Local.gaussian_neg.map_eq]
  simp only [he,Pi.neg_apply,integral_neg] at ha
  linarith

theorem jump_bound (hg : LipschitzWith 1 g) (j : ℕ) {d : ℝ} (hd : 0 < d) :
    ((stdGaussian E).prod (stdGaussian E)).real {p |
      d < |g p.1 - probe g p.1 p.2 j|} ≤ 2*exp (-(d^2/(8*decay j))) := by
  have u := hg.continuous.measurable
  have hm : MeasurableSet {p : E × E | d < |g p.1 - probe g p.1 p.2 j|} := by
    unfold probe smooth
    exact measurableSet_lt measurable_const (by fun_prop)
  rw [← (reflect_law j).measureReal_preimage hm.nullMeasurableSet]
  refine prod_le ((reflect_law j).measurable hm) (by positivity) fun x => ?_
  have a := scaled_tail (jump_lip hg j x) hd
  simp only [jump_mean u,sub_zero] at a
  convert a using 2
  ext v
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,probe,reflected_point]
  rfl

end GaussianTilts.Latency
