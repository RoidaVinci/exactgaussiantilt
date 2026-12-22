module

public import GaussianTilts.Statements
public import GaussianTilts.PaperRoundingProof

@[expose] public section

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

variable {d : ℕ} {Y : Type} [MeasurableSpace Y]

theorem floor_admissible (n : ℕ) (f : E d → ℝ) :
    Admissible n f (fun k => ⌊(2:ℝ)^n * gridValue n f k⌋) := by
  intro k
  let a := (2:ℝ)^n
  let x := gridValue n f k
  have ha : 0 < a := by unfold a; positivity
  change |(⌊a*x⌋:ℝ)/a - x| ≤ 1/a
  rw [show (⌊a*x⌋:ℝ)/a - x = ((⌊a*x⌋:ℝ) - a*x)/a by
    rw [sub_div,mul_div_cancel_left₀ _ ha.ne'],abs_div,abs_of_pos ha]
  apply div_le_div_of_nonneg_right _ ha.le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (a*x),Int.lt_floor_add_one (a*x)]

/-- Decode the finite reply history without changing any query index,
the random tape, the reported value or the length of the transcript. -/
def Algorithm.integerTree (A : Algorithm (Fin d → ℤ) Y) (n : ℕ) : IntegerTree d Y where
  Ω := A.Ω
  μ := A.μ
  action m p := A.action m (p.1,fun j => (p.2 j : ℝ)/(2:ℝ)^n)
  valid m := (A.valid m).comp (measurable_fst.prodMk (Measurable.of_eval fun j =>
    (measurable_of_countable (fun z : ℤ => (z : ℝ)/(2:ℝ)^n)).comp
      ((measurable_pi_apply j).comp measurable_snd)))

theorem Algorithm.integerTree_ends {A : Algorithm (Fin d → ℤ) Y} {n : ℕ}
    {v : (Fin d → ℤ) → ℤ} {t : A.Ω} {y : Y} {m : ℕ}
    (h : A.EndsAt (fun k => (v k : ℝ)/(2:ℝ)^n) t y m) :
    (A.integerTree n).EndsAt v t y m := h

theorem integerGrid : IntegerGridClaim := by
  refine ⟨fun _ n f => floor_admissible n f,?_⟩
  intro r hr
  obtain ⟨K,D,hK,hD,h⟩ := (corollary10 r hr).2
  refine ⟨K,D,hK,hD,?_⟩
  intro d L ε hd hL hε hε'
  obtain ⟨n,hn,hg⟩ := h d L ε hd hL hε hε'
  refine ⟨n,hn,?_⟩
  intro Y _ ρ hρ
  obtain ⟨A,hA⟩ := hg Y ρ hρ
  refine ⟨A.integerTree n,?_⟩
  intro f hf v hv
  obtain ⟨y,N,hy,hN,ht,htv,hc⟩ := hA f hf (fun k => (v k : ℝ)/(2:ℝ)^n) hv
  exact ⟨y,N,hy,hN,ht.mono fun _ h => Algorithm.integerTree_ends h,htv,hc⟩

end GaussianTilts.Paper
