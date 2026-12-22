module

public import GaussianTilts.MissWordProgram

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Word

open Paper

variable {Q Y X : Type} [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableSpace X]
    {C C' r ε : ℝ}

theorem cut_run (hr : 1 ≤ r) (he : 0 < ε) (hc : 0 < C) (hc' : C ≤ C')
    {A : Algorithm Q Y} {q : Q → ℝ} (fallback : Y) {ρ : Y → X} (hρ : Measurable ρ)
    {ν : Measure Y} {τ : Measure X}
    (hv : TVLe (ν.map ρ) τ (ε/4))
    (hh : A.Solves q r (ENNReal.ofReal C) (fun μ => TVLe μ ν (ε/2))) :
    BoundedRun (A.cut (maxCalls C ε r) fallback) q r (maxCalls C ε r) (ENNReal.ofReal C')
      (fun μ => TVLe (μ.map ρ) τ ε) := by
  obtain ⟨y,N,hy,hN,hend,ht,hcN⟩ := hh
  let n := maxCalls C ε r
  let z t := if N t ≤ n then y t else fallback
  have hu : TVLe (A.μ.map z) (A.μ.map y) (ε/4) :=
    fun s hs => (A.cut_law n fallback y N hy hN s hs).trans
      (markov_work (by linarith) hc he hN hcN)
  refine ⟨A.cut_capped _ _,z,fun t => min (N t) n,
    Measurable.ite (measurableSet_le hN measurable_const) hy measurable_const,
    hN.min measurable_const,hend.mono fun _ h => h.cut n _,?_,?_⟩
  · intro s hs
    change |((A.μ.map z).map ρ).real s - τ.real s| ≤ ε
    have h₁ := abs_le.mp (hu.map hρ s hs)
    have h₂ := abs_le.mp (ht.map hρ s hs)
    have h₃ := abs_le.mp (hv s hs)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · refine le_trans ?_ (hcN.trans (ENNReal.ofReal_le_ofReal hc'))
    apply ENNReal.rpow_le_rpow _ (by positivity)
    exact lintegral_mono fun t => ENNReal.rpow_le_rpow
      (Nat.cast_le.mpr (min_le_left (N t) n)) (by linarith)

variable {d n N B b : ℕ} {R : Fin d → ℝ → ℝ}

/-- The unbounded integer tree is used only as a specification for the
simulation. All accesses made by the implementation have a finite index. -/
def Grid (d n : ℕ) (L r C ε : ℝ) :=
  ∀ (Y : Type) [MeasurableSpace Y] (ρ : E d → Y), Measurable ρ →
    ∃ A : IntegerTree d Y, ∀ f, Lip L f → ∀ v, Admissible n f v →
    ∃ (y : A.Ω → Y) (M : A.Ω → ℕ), Measurable y ∧ Measurable M ∧
      (∀ᵐ t ∂A.μ, A.EndsAt v t (y t) (M t)) ∧
      TVLe (A.μ.map y) ((tilt f).map ρ) ε ∧ work A.μ M r ≤ ENNReal.ofReal C

theorem implement (hr : 1 ≤ r) (he : 0 < ε) (hc : 0 < C) (hc' : C ≤ C')
    (hg : Grid d n (√(B:ℝ)) r C (ε/2)) (hR : ∀ i, Nearest b (R i)) (N : ℕ) :
    let u := radius d B ε
    let M := u*2^n
    let J := (u+1)*2^b
    ∃ A : Algorithm (CodePoint d M) (CodePoint d J),
       ∀ f, Lip (√(B:ℝ)) f → |f 0| ≤ 1 →
       ∀ v : CodePoint d M → Code N, FitsTable n f v →
       BoundedRun A (signedValue n ∘ v) r (maxCalls C ε r) (ENNReal.ofReal C')
         (fun ν => roundedTV R ε f (ν.map (decodePoint b))) := by
  intro u M J
  obtain ⟨T,hT⟩ := hg _ _ (output_measurable u hR)
  let a : CodePoint d J := fun _ => pack _ 0
  refine ⟨(finite T n M).cut (maxCalls C ε r) a,?_⟩
  intro f hf _ v hv
  have h₁ := clip_input u (Real.sqrt_nonneg _) hf
  obtain ⟨y,m,hy,hm,ht,htv,hcN⟩ := hT _ h₁ _ (extend_admissible hv)
  exact cut_run hr he hc hc' (A := finite T n M) a
    (ρ := decodePoint b) (measurable_of_countable _) (finite_tv he hf hR)
    ⟨y,m,hy,hm,ht.mono (fun _ h => finite_ends n h),htv,hcN⟩

end GaussianTilts.Miss.Word
