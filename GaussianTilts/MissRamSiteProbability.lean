module

public import GaussianTilts.MissRamAdaptiveSites
public import GaussianTilts.MissRamTape

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM.Sites

variable {I H X : Type} [Fintype I] [DecidableEq I]

def fieldLaw (I : Type) [Fintype I] (q : ℕ) :=
  Measure.pi (fun _ : I => uniform q)

instance field_probability (I : Type) [Fintype I] (q : ℕ) :
    IsProbabilityMeasure (fieldLaw I q) := by unfold fieldLaw;infer_instance

theorem field_count (I : Type) [Fintype I] [DecidableEq I] (q : ℕ) :
    fieldLaw I q =
      (Fintype.card (Field I (Reg q)) : ℝ≥0∞)⁻¹ • Measure.count := by
  refine Measure.ext_of_singleton fun t => ?_
  rw [fieldLaw, Measure.pi_singleton,smul_apply,smul_eq_mul,Measure.count_singleton,mul_one]
  simp only [uniform,smul_apply,smul_eq_mul,Measure.count_singleton,mul_one,
    Finset.prod_const,Finset.card_univ,Field,Fintype.card_fun,Reg,Fintype.card_fin,
    Nat.cast_pow,ENNReal.inv_pow]

theorem field_event (q : ℕ) (s : Set (Field I (Reg q))) [Fintype s] :
    (fieldLaw I q).real s = Fintype.card s / (Fintype.card (Field I (Reg q)):ℝ) := by
  classical
  rw [field_count,measureReal_def,smul_apply,smul_eq_mul,
    Measure.count_apply_finite _ (Set.toFinite _),
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    div_eq_inv_mul]
  have he : (Set.toFinite s).toFinset.card = Fintype.card s := by
    rw [show (Set.toFinite s).toFinset = s.toFinset by ext;simp,Set.toFinset_card]
  rw [he]

variable [Fintype H] {q : ℕ}

theorem Reader.probability (P : Reader I H (Reg q) X) (Q : ℕ) :
    (fieldLaw I q).real {t | P.bad Q t} ≤ (Q*(Fintype.card H:ℝ))^2/(2:ℝ)^q := by
  classical
  let _ : Nonempty (Reg q) := ⟨word q 0⟩
  have h₀ : 0 < Fintype.card (Field I (Reg q)) := Fintype.card_pos
  rw [field_event,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (↑(Fintype.card _):ℝ)]
  have hp := P.count Q
  rw [Fintype.card_fin] at hp
  exact_mod_cast hp

end GaussianTilts.Paper.RAM.Sites
