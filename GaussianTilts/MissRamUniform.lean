module

public import GaussianTilts.MissRamClock
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM

/-! Coupling a uniform real draw to a genuine w-bit word. -/
def sat (w j : ℕ) : Reg w :=
  ⟨min (2^w-1) j,by have hh : 0 < 2^w := by positivity
                    exact lt_of_le_of_lt (min_le_left _ _) (by omega)⟩

def quantize (w : ℕ) (u : unitInterval) := sat w ⌊(u:ℝ) * 2^w⌋₊

theorem quantize_measurable (w : ℕ) : Measurable (quantize w) :=
  (measurable_of_countable (sat w)).comp
    (measurable_subtypeVal.mul measurable_const).nat_floor

theorem quantize_floor (w : ℕ) (u : unitInterval) :
    ((quantize w u).val:ℝ) ≤ (u:ℝ)*2^w ∧
      (u:ℝ)*2^w ≤ ((quantize w u).val:ℝ)+1 := by
  have hu := u.2.1
  have h₀ := u.2.2
  unfold quantize sat
  dsimp only
  refine ⟨le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (by positivity)),?_⟩
  rcases min_choice (2^w-1) ⌊(u:ℝ)*2^w⌋₊ with h|h
  · rw [h,Nat.cast_sub (by exact one_le_pow₀ (by norm_num : 1 ≤ (2:ℕ))),Nat.cast_one,
      sub_add_cancel,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by positivity) h₀
  · rw [h]
    exact (Nat.lt_floor_add_one _).le

theorem uniform_singleton (w : ℕ) (j : Reg w) :
    uniform w {j} = ENNReal.ofReal (1/(2:ℝ)^w) := by
  rw [uniform,smul_apply,Measure.count_singleton,smul_eq_mul,mul_one,one_div,
    ENNReal.ofReal_inv_of_pos (by positivity),← Nat.cast_ofNat (R := ℝ) (n := 2),
    ← Nat.cast_pow, ENNReal.ofReal_natCast]

theorem quantize_law (w : ℕ) :
    MeasurePreserving (quantize w) volume (uniform w) := by
  refine ⟨quantize_measurable w,Measure.ext_of_singleton fun j => ?_⟩
  rw [Measure.map_apply (quantize_measurable _) (measurableSet_singleton _),
    uniform_singleton,unitInterval.volume_apply]
  let a := (j.val:ℝ)/2^w
  let b := ((j.val:ℝ)+1)/2^w
  have hp : (0:ℝ) < 2^w := by positivity
  have hb : b ≤ 1 := by
    rw [show b = _ from rfl,div_le_iff₀ hp,one_mul]
    exact_mod_cast j.isLt
  have hba : b-a = 1/2^w := by unfold a b;ring
  refine le_antisymm ?_ ?_
  · rw [← hba,← Real.volume_Icc]
    apply measure_mono
    rintro _ ⟨u,hu,rfl⟩
    change quantize w u = j at hu
    have h := quantize_floor w u
    rw [hu] at h
    exact ⟨(div_le_iff₀ hp).mpr h.1,(le_div_iff₀ hp).mpr h.2⟩
  · rw [← hba,← Real.volume_Ico]
    apply measure_mono
    rintro x ⟨hx,hx'⟩
    have hx₀ : 0 ≤ x := le_trans (show 0 ≤ a by unfold a;positivity) hx
    refine ⟨⟨x,hx₀,hx'.le.trans hb⟩,?_,rfl⟩
    change sat w ⌊x*2^w⌋₊ = j
    rw [(Nat.floor_eq_iff (by positivity : 0 ≤ x*2^w)).mpr
      ⟨(div_le_iff₀ hp).mp hx,(lt_div_iff₀ hp).mp hx'⟩]
    exact Fin.ext (min_eq_right (Nat.le_sub_one_of_lt j.isLt))

def units (m : ℕ) := Measure.pi (fun _ : Fin m => (volume : Measure unitInterval))

instance units_probability (m : ℕ) : IsProbabilityMeasure (units m) := by
  unfold units
  infer_instance

def quantized (w : ℕ) (u : Reg w → unitInterval) : Tape w := quantize w ∘ u

theorem quantized_law (w : ℕ) :
    MeasurePreserving (quantized w) (units (2^w)) (tapeLaw w) :=
  measurePreserving_pi _ _ (f := fun _ => quantize w) fun _ => quantize_law w

end GaussianTilts.Paper.RAM
