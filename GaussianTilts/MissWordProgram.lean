module

public import GaussianTilts.MissWordTV
public import GaussianTilts.MissWordCap

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Word

open Paper

variable {n M N d m u : ℕ} {Y : Type} [MeasurableSpace Y] {f : E d → ℝ}

def raw {N : ℕ} (i : Code N) := (i.val : ℤ) - N
def read (n : ℕ) (x : ℝ) := ⌊(2:ℝ)^n * x⌋
def encode (M : ℕ) (z : Fin d → ℤ) : CodePoint d M := pack M ∘ z

theorem raw_eq (n : ℕ) (x : Code N) : (raw x : ℝ) / (2:ℝ)^n = signedValue n x := by
  unfold raw signedValue
  push_cast
  ring

theorem read_value (n : ℕ) (x : Code N) : read n (signedValue n x) = raw x := by
  rw [← raw_eq,read,mul_div_cancel₀ _ (by positivity),Int.floor_intCast]

def extend (v : CodePoint d M → Code N) (z : Fin d → ℤ) := raw (v (encode M z))

theorem extend_admissible {v : CodePoint d (u*2^n) → Code N} (hv : FitsTable n f v) :
    Admissible n (f ∘ clip u) (extend v) := by
  intro z
  have he : decodePoint n (encode (u*2^n) z) = clip u (gridPoint n z) := query_decode _ _ _
  have h := hv (encode (u*2^n) z)
  rw [he] at h
  rw [extend,raw_eq]
  exact h

/-- Clipping a query is deterministic. In the actual run the simulated
integer reply is obtained from the same signed word at the clipped point. -/
def finite (A : IntegerTree d Y) (n M : ℕ) : Algorithm (CodePoint d M) Y where
  Ω := A.Ω
  μ := A.μ
  action m p := Sum.map (encode M) id
    (A.action m (p.1,fun j => read n (p.2 j)))
  valid m := ((measurable_of_countable (encode M)).sumMap measurable_id).comp
    ((A.valid m).comp (measurable_fst.prodMk (Measurable.of_eval fun j =>
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)).floor)))

theorem finite_action (A : IntegerTree d Y) (n : ℕ) (v : CodePoint d M → Code N) (t : A.Ω)
    (z : Fin m → Fin d → ℤ) :
    (finite A n M).action m (t,(signedValue n ∘ v) ∘ (encode M ∘ z)) =
      Sum.map (encode M) id (A.action m (t,extend v ∘ z)) := by
  simp [finite,Function.comp_def,read_value,extend]

theorem finite_ends {A : IntegerTree d Y} {v : CodePoint d M → Code N} {t : A.Ω} {y : Y}
    (n : ℕ) (ht : A.EndsAt (extend v) t y m) :
    (finite A n M).EndsAt (signedValue n ∘ v) t y m := by
  obtain ⟨z,hq,hy⟩ := ht
  refine ⟨encode M ∘ z,fun i => ?_,?_⟩
  · have h := finite_action A n v t (fun j : Fin i.val => z ⟨j.val,j.isLt.trans i.isLt⟩)
    exact h.trans (congrArg (Sum.map (encode M) id) (hq i))
  · exact (finite_action A n v t z).trans (congrArg (Sum.map (encode M) id) hy)

end GaussianTilts.Miss.Word
