module

public import GaussianTilts.TransportLine

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! Split one Euclidean Gaussian coordinate, preserving all the interpolation data. -/
variable {d : ℕ}

def join (x : Space d) (a : ℝ) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) a x.ofLp)

def rest (z : Space (d+1)) : Space d := WithLp.toLp 2 (fun i : Fin d => z i.succ)

@[simp] theorem join_zero (x : Space d) (a : ℝ) : join x a 0 = a := by
  simp [join]

@[simp] theorem join_succ (x : Space d) (a : ℝ) (i : Fin d) : join x a i.succ = x i := by
  simp [join]

@[simp] theorem rest_join (x : Space d) (a : ℝ) : rest (join x a) = x := by
  ext i
  simp [rest]

@[simp] theorem join_rest (z : Space (d+1)) : join (rest z) (z 0) = z := by
  ext i
  cases i using Fin.cases <;> simp [rest]

theorem join_continuous :
    Continuous (fun z : Space d × ℝ => join z.1 z.2) := by
  have h := (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_fst (Y := ℝ))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)).comp
    (continuous_snd.finCons (A := fun _ : Fin (d+1) => ℝ) h)

theorem rest_continuous : Continuous (rest (d := d)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  exact continuous_pi fun i => PiLp.continuous_apply 2 (fun _ => ℝ) i.succ

theorem join_measurable {X : Type*} [MeasurableSpace X] {f : X → Space d} {g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun z => join (f z) (g z)) :=
  join_continuous.measurable.comp (hf.prodMk hg)

theorem join_norm (x y : Space d) (a b : ℝ) :
    ‖join x a - join y b‖^2 = ‖a-b‖^2 + ‖x-y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp

theorem join_norm_eq (x y : Space d) (a : ℝ) :
    ‖join x a - join y a‖ = ‖x-y‖ := by
  have := join_norm x y a a
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem join_norm_eq' (x : Space d) (a b : ℝ) :
    ‖join x a - join x b‖ = ‖a-b‖ := by
  have := join_norm x x a b
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem join_interpolate (x y : Space d) (a b t : ℝ) :
    interpolate (join x a) (join y b) t = join (interpolate x y t) (interpolate a b t) := by
  ext i
  cases i using Fin.cases <;> simp [interpolate]

theorem join_correction (x y : Space d) (a b t U V : ℝ) :
    correction t (U + V) (join x a) (join y b) = correction t U x y * correction t V a b := by
  change density (-t*(U+V) + s t*‖join y b-join x a‖^2/2) =
    density (-t*U + s t*‖y-x‖^2/2) * density (-t*V + s t*‖b-a‖^2/2)
  rw [join_norm, ← density_add]
  congr 1
  ring

abbrev coordinates (d : ℕ) := Measure.pi (fun _ : Fin d => seedLaw)

theorem lintegral_toLp {F : Space d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂gaussian d) = ∫⁻ x, F (WithLp.toLp 2 x) ∂coordinates d := by
  rw [gaussian, ← map_pi_eq_stdGaussian, lintegral_map hF
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable]

theorem lintegral_join {F : Space (d+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂gaussian (d+1)) = ∫⁻ x, ∫⁻ a, F (join x a) ∂seedLaw ∂gaussian d := by
  have hG : Measurable (fun x => ∫⁻ a, F (join x a) ∂seedLaw) :=
    Measurable.lintegral_prod_right' (hF.comp join_continuous.measurable)
  have hM := (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => seedLaw) 0).symm
  have h' : Measurable (fun x : Fin (d+1) → ℝ => F (WithLp.toLp 2 x)) :=
    hF.comp (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)).measurable
  rw [lintegral_toLp hF, lintegral_toLp hG]
  refine (hM.lintegral_comp h').symm.trans ?_
  refine (lintegral_prod_symm _ (μ := seedLaw) (ν := coordinates d)
    (h'.comp hM.measurable).aemeasurable).trans ?_
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
  rfl

end GaussianTilts.Transport
