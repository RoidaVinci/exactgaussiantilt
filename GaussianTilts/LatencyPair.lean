module

public import GaussianTilts.LatencyCodeReverse
public import GaussianTilts.Additional
public import GaussianTilts.PaperRoutineProof

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Search Lip)
open Paper.Search (H base)
abbrev Double (d : ℕ) := WithLp 2 (E d × E d)
variable {d : ℕ} {f : E d → ℝ} {L : ℝ}

def normalized (L : ℝ) (f : E d → ℝ) (z : Double d) :=
  H f z.ofLp / (2*max 1 L)

theorem pair_transfer (d : ℕ) : MeasurePreserving (WithLp.toLp 2) (base d)
    (stdGaussian (Double d)) :=
  ⟨(WithLp.prod_continuous_toLp 2 _ _).measurable, Local.stdGaussian_pair⟩

theorem scale_pos (L : ℝ) : 0 < 2*max 1 L := by linarith [le_max_left (1:ℝ) L]

theorem height_eq (L : ℝ) (f : E d → ℝ) (z : Double d) :
    2*max 1 L*normalized L f z = H f z.ofLp :=
  mul_div_cancel₀ _ (scale_pos _).ne'

theorem high_eq (L B : ℝ) (f : E d → ℝ) (z : Double d) :
    high (max 1 L) B (normalized L f z) ↔ z.ofLp ∈ Search.high L B f := by
  rw [high,height_eq]
  rfl

theorem normalize_lip (hL : 0 ≤ L) (hf : Lip L f) :
    LipschitzWith 1 (normalized L f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hn := WithLp.prod_norm_sq_eq_of_L2 (x-y)
  have hu : ‖x.ofLp.1 - y.ofLp.1‖ ≤ ‖x-y‖ :=
    le_of_sq_le_sq (by rw [hn]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  have hv : ‖x.ofLp.2 - y.ofLp.2‖ ≤ ‖x-y‖ :=
    le_of_sq_le_sq (by rw [hn]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,normalized,normalized,← sub_div,abs_div,
    abs_of_pos (scale_pos L),div_le_iff₀ (scale_pos L)]
  have a := hf x.ofLp.1 y.ofLp.1
  have b := hf x.ofLp.2 y.ofLp.2
  rw [H,H,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (le_trans (add_le_add a b) ?_)
  nlinarith [mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) L) (norm_nonneg (x-y))]

theorem center (hL : 0 ≤ L) (hf : Lip L f) :
    (∫ z, normalized L f z ∂stdGaussian (Double d)) = 0 := by
  have h := (normalize_lip hL hf).continuous.measurable
  rw [← (pair_transfer d).map_eq, integral_map (pair_transfer d).measurable.aemeasurable
    h.aestronglyMeasurable]
  let u := fun z : E d × E d => normalized L f (WithLp.toLp 2 z)
  have hm : Measurable u := h.comp (pair_transfer d).measurable
  have he : (∫ z, u (Prod.swap z) ∂base d) = ∫ z, u z ∂base d := by
    rw [← integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable,
      Measure.measurePreserving_swap.map_eq]
  have a (z : E d × E d) : u (Prod.swap z) = -u z := by
    simp [u,normalized,H,← neg_div]
  simp_rw [a] at he
  rw [integral_neg] at he
  change (∫ z, u z ∂base d) = 0
  linarith

def read (d : ℕ) (L : ℝ) : Program (E d) (Double d) ℝ :=
  ((Program.query (fun p => p.ofLp.1) (WithLp.prod_continuous_ofLp 2 _ _).measurable.fst).pair
    (Program.query (fun p => p.ofLp.2) (WithLp.prod_continuous_ofLp 2 _ _).measurable.snd)).post
    (fun h => (h.1-h.2)/(2*max 1 L)) (by fun_prop)

theorem reads (L : ℝ) (f : E d → ℝ) : Code.Reads (read d L) f (normalized L f) := by
  intro z
  have a := Program.runs_query f (WithLp.prod_continuous_ofLp 2 (E d) (E d)).measurable.fst z
  have b := Program.runs_query f (WithLp.prod_continuous_ofLp 2 (E d) (E d)).measurable.snd z
  exact (a.le.pair b.le).post (g:=fun h => (h.1-h.2)/(2*max 1 L)) (by fun_prop)

end GaussianTilts.Latency
