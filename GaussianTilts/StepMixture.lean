module

public import GaussianTilts.StepLocalLaw
public import GaussianTilts.LocalTapes

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω]

open Allocation
variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure Ω} {η : Measure U} {ν : Measure V}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]

def weight (d : ℕ) (n : ℝ) := kappa n * Local.mass d
def mass (d : ℕ) (n : ℝ) := 1 + weight d n

theorem weight_pos (d : ℕ) (n : ℝ) : 0 < weight d n :=
  mul_pos (kappa_pos n) (Local.mass_pos d)
theorem mass_ge (d : ℕ) (n : ℝ) : 1 ≤ mass d n :=
  le_add_of_nonneg_right (weight_pos d n).le
theorem mass_pos (d : ℕ) (n : ℝ) : 0 < mass d n :=
  zero_lt_one.trans_le (mass_ge _ _)

/-- Branch selection is part of the fixed tape law. It uses only the known
coarse proposal mass and the public step size. -/
def backLaw (d : ℕ) (μ : Measure Ω) (m : ℕ) (η : Measure U) (ν : Measure V) (n : ℝ) :
    Measure (BackTape d Ω m U V) :=
  (ENNReal.ofReal (mass d n))⁻¹ • ((centralLaw d μ m η).map Sum.inl +
    ENNReal.ofReal (weight d n) • (localLaw d μ m ν).map Sum.inr)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν] in
theorem back_integral (n : ℝ) {H : BackTape d Ω m U V → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ t, H t ∂backLaw d μ m η ν n) =
    (ENNReal.ofReal (mass d n))⁻¹ * ((∫⁻ z, H (.inl z) ∂centralLaw d μ m η) +
      ENNReal.ofReal (weight d n) * ∫⁻ z, H (.inr z) ∂localLaw d μ m ν) := by
  rw [backLaw,lintegral_smul_measure,lintegral_add_measure,lintegral_smul_measure,
    lintegral_map hH measurable_inl,lintegral_map hH measurable_inr]
  rfl

instance back_probability (d : ℕ) (m : ℕ) (n : ℝ) :
    IsProbabilityMeasure (backLaw d μ m η ν n) := by
  constructor
  have he := back_integral (d:=d) (μ:=μ) (m:=m) (η:=η) (ν:=ν)
    (H := fun _ => 1) n measurable_const
  have ha : ENNReal.ofReal (mass d n) = 1 + ENNReal.ofReal (weight d n) := by
    rw [mass, ENNReal.ofReal_add zero_le_one (weight_pos _ _).le,ENNReal.ofReal_one]
  simp only [lintegral_const,one_mul,measure_univ,mul_one,← ha] at he
  exact he.trans (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mass_pos _ _)).ne'
    ENNReal.ofReal_ne_top)

namespace Sensor
variable (p : Sensor d Ω)

def reverse (n : ℝ) (M : Operations (Space d) U V) : BackTape d Ω m U V → Result (Space d) :=
  Sum.elim (p.fromCentral n M.S) (p.fromLocal n M)

theorem raw_score_meas {S : Space d → U → ℝ} (hS : Measurable (Function.uncurry S)) (n : ℝ) :
    Measurable (Function.uncurry (p.score (m:=m) n S)) :=
  (p.R_meas.comp measurable_fst).add (p.activated_meas n hS)

theorem reverse_meas (n : ℝ) (M : Operations (Space d) U V) :
    Measurable (p.reverse (m:=m) n M) := by
  refine Measurable.sumElim ?_ (p.fromLocal_meas _ _)
  exact measurable_inr.comp ((((measurable_pi_apply none).comp
    (p.selected_meas.comp measurable_fst)).fst).prodMk
    ((p.raw_score_meas M.measurableS n).comp
      ((p.selected_meas.comp measurable_fst).prodMk measurable_snd)))

omit [MeasurableSpace U] in
theorem raw_score_pos {S : Space d → U → ℝ} (hs : ∀ w u, 0 < S w u) (n : ℝ)
    (z : Batch d Ω m) (a : U) : 0 < p.score n S z a :=
  add_pos_of_pos_of_nonneg (p.R_pos z) (p.activated_nonneg n hs (z,a))

theorem reverse_pos (n : ℝ) (M : Operations (Space d) U V) (t : BackTape d Ω m U V)
    (w : Space d) (a : ℝ) (h : p.reverse n M t = .inr (w,a)) : 0 < a := by
  rcases t with z|z
  · have he : p.score n M.S (p.selected z.1) z.2 = a := congrArg Prod.snd (Sum.inr.inj h)
    exact (p.raw_score_pos M.sPos _ _ _).trans_eq he
  · change p.fromLocal n M z = .inr (w,a) at h
    dsimp only [fromLocal] at h
    split at h
    · rename_i he
      rw [← (Prod.mk.inj (Sum.inr.inj h)).2]
      exact add_pos (p.R_pos _) (mul_pos (kappa_pos _) (M.scorePos _ he.1))
    · contradiction

end Sensor
end Step
end GaussianTilts
