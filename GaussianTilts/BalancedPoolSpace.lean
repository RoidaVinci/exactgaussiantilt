module
public import GaussianTilts.BalancedReindex

@[expose] public section

/-! Isometric Gaussian coordinates for the pool and the distinguished direction. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Finset
set_option maxHeartbeats 560000

theorem integral_mp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : MeasurePreserving p μ ν)
    {G : Y → ℝ} (hG : Measurable G) : (∫ x, G (p x) ∂μ) = ∫ y, G y ∂ν := by
  rw [← integral_map hp.measurable.aemeasurable hG.aestronglyMeasurable,hp.map_eq]

abbrev AnchorSpace (d : ℕ) := PiLp 2 (fun _ : Fin 16 => E d)
abbrev Pooled (d : ℕ) := WithLp 2 (E d × AnchorSpace d)

def flatten (u : Pooled d) : Pool d := (u.ofLp.1,u.ofLp.2.ofLp)

theorem release_anchors : MeasurePreserving (fun x : AnchorSpace d => x.ofLp)
    (stdGaussian (AnchorSpace d)) (anchorLaw d) := by
  have hm := (PiLp.continuous_ofLp 2 (fun _ : Fin 16 => E d)).measurable
  refine ⟨hm,?_⟩
  rw [← Local.stdGaussian_family,Measure.map_map hm (PiLp.continuous_toLp 2 _).measurable]
  exact Measure.map_id

theorem release_pool : MeasurePreserving (fun x : Pooled d => x.ofLp)
    (stdGaussian (Pooled d)) ((stdGaussian (E d)).prod (stdGaussian (AnchorSpace d))) := by
  have hm := (WithLp.prod_continuous_ofLp 2 (E d) (AnchorSpace d)).measurable
  refine ⟨hm,?_⟩
  rw [← Local.stdGaussian_pair,Measure.map_map hm (WithLp.prod_continuous_toLp 2 _ _).measurable]
  exact Measure.map_id

theorem flatten_law : MeasurePreserving (flatten (d := d))
    (stdGaussian (Pooled d)) (poolLaw d) :=
  ((MeasurePreserving.id _).prod release_anchors).comp release_pool

abbrev poolDim (d : ℕ) := Module.finrank ℝ (Pooled d)

def unpack (u : E (poolDim d)) : Pool d :=
  flatten ((stdOrthonormalBasis ℝ (Pooled d)).repr.symm u)

theorem unpack_law : MeasurePreserving (unpack (d := d))
    (stdGaussian (E (poolDim d))) (poolLaw d) :=
  let A := (stdOrthonormalBasis ℝ (Pooled d)).repr.symm
  flatten_law.comp ⟨A.continuous.measurable,stdGaussian_map A⟩

def poolDist (z y : Pool d) :=
  dist z.1 y.1 ^ 2 + ∑ i, dist (z.2 i) (y.2 i)^2

theorem flatten_dist (u v : Pooled d) : poolDist (flatten u) (flatten v) = dist u v^2 := by
  simp only [poolDist,flatten,dist_eq_norm]
  rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ (u-v).snd]
  rfl

theorem unpack_dist (u v : E (poolDim d)) :
    poolDist (unpack u) (unpack v) = dist u v^2 := by
  rw [unpack,unpack,flatten_dist,(stdOrthonormalBasis ℝ (Pooled d)).repr.symm.isometry.dist_eq]

theorem rotate_dist (θ : ℝ) (x y : Pair d) :
    dist (Local.rotate θ x).1 (Local.rotate θ y).1 ^ 2 +
      dist (Local.rotate θ x).2 (Local.rotate θ y).2 ^ 2 =
        dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2 := by
  have he : Local.rotate θ (x-y) = Local.rotate θ x - Local.rotate θ y := by
    simp only [Local.rotate,Local.position,Local.speed,Prod.fst_sub,Prod.snd_sub,smul_sub]
    ext1 <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> abel
  have h := Local.rotate_sq θ (x-y)
  change ‖(Local.rotate θ (x-y)).1‖^2 + ‖(Local.rotate θ (x-y)).2‖^2 = _ at h
  rw [he] at h
  simp only [dist_eq_norm]
  exact h

theorem place_dist (a : Fin 16) (θ : ℝ) (x y : Pool d) (w v : E d) :
    poolDist (place a θ x w) (place a θ y v) ≤ poolDist x y + dist w v^2 := by
  have he : (∑ i ∈ univ.erase a, dist ((place a θ x w).2 i) ((place a θ y v).2 i)^2) =
      ∑ i ∈ univ.erase a, dist (x.2 i) (y.2 i)^2 := by
    exact sum_congr rfl fun i hi => by
      simp only [place,Function.update_of_ne (mem_erase.mp hi).1]
  unfold poolDist
  rw [← add_sum_erase _ _ (mem_univ a),he,← add_sum_erase _ (fun i => dist (x.2 i) (y.2 i)^2)
    (mem_univ a)]
  simp only [place,Function.update_self]
  have hr := rotate_dist θ (x.1,w) (y.1,v)
  simp only at hr
  linarith [sq_nonneg (dist (x.2 a) (y.2 a))]

end GaussianTilts.Paper.Balanced.Wrapper
