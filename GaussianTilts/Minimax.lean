module

public import GaussianTilts.Oracle

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

variable {d : ℕ} {r s ε δ L B ξ : ℝ}

/-- Uniform TV guarantee, on every scalar Lipschitz oracle. -/
def Accurate (P : Sampler d) (L ε : ℝ) : Prop :=
  ∀ f, IsInput L f → (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧
    TVLe (seedLaw.map (P.out f)) (target f) ε

def Estimates (P : Estimator d) (L τ α : ℝ) : Prop :=
  ∀ f, IsInput L f → (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧
    1 - α ≤ seedLaw.real {t | |P.out f t - logZ f| ≤ τ}

def worstCost {Y : Type} [MeasurableSpace Y] (P : Policy d Y) (L r : ℝ) : ℝ≥0∞ :=
  ⨆ f, ⨆ _ : IsInput L f, P.cost r f

/-- Only policies accurate on the entire input class contribute to the infimum.
An empty infimum, or a divergent r-th moment, has cost ∞. -/
def complexity (ε r L : ℝ) : ℝ≥0∞ :=
  ⨆ d : ℕ, ⨅ P : Sampler (d+1), ⨅ _ : Accurate P L ε, worstCost P L r

def estimationCost (τ α L : ℝ) : ℝ≥0∞ :=
  ⨆ d : ℕ, ⨅ P : Estimator (d+1), ⨅ _ : Estimates P L τ α, worstCost P L 1

def ExactOn (P : Sampler d) (B ξ r D : ℝ) : Prop :=
  ∀ f, IsObserved B ξ f → (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧
    seedLaw.map (P.out f) = target f ∧ P.cost r f ≤ ENNReal.ofReal (D * scale B)

/-- The uniform constant form of Theorem 5. -/
def RobustBound (r c D : ℝ) : Prop :=
  ∀ (d : ℕ) (B ξ : ℝ), 0 ≤ B → 0 ≤ ξ → ξ ≤ tolerance d B c →
    ∃ P : Sampler d, ExactOn P B ξ r D

def RobustTheorem : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ RobustBound r c D

def LowerOrder (ε : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop,
    ENNReal.ofReal (a * rate L) ≤ complexity ε 1 L

/-- All the cost inequalities of Theorem 1, including independence of the lower
constant from r and independence of both upper constants from ε. -/
def SharpOrder : Prop :=
  (∀ ε : ℝ, 0 ≤ ε → ε < 1 → LowerOrder ε) ∧
  (∀ r : ℝ, 1 ≤ r → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    (∀ᶠ L : ℝ in atTop, complexity 0 r L ≤ ENNReal.ofReal (C * rate L)) ∧
    (∀ L : ℝ, 0 ≤ L → complexity 0 r L ≤ ENNReal.ofReal (D * scale (L^2)))) ∧
  ∀ ε r L : ℝ, 0 ≤ ε → 1 ≤ r →
    complexity ε 1 L ≤ complexity ε r L ∧ complexity ε r L ≤ complexity 0 r L

theorem cost_le_worst {Y : Type} [MeasurableSpace Y] (P : Policy d Y)
    {f : Space d → ℝ} (hf : IsInput L f) : P.cost r f ≤ worstCost P L r :=
  le_iSup_of_le f (le_iSup_of_le hf le_rfl)

theorem complexity_mono (hε : ε ≤ δ) (hr : r ≤ s) :
    complexity δ r L ≤ complexity ε s L := by
  apply iSup_mono
  intro d
  refine le_iInf fun P => le_iInf fun hp => ?_
  have h' : Accurate P L δ :=
    fun f hf => ⟨(hp f hf).1, (hp f hf).2.mono hε⟩
  refine iInf_le_of_le P (iInf_le_of_le h' ?_)
  exact iSup_mono fun f => iSup_mono fun hf => P.cost_mono hf.measurable hr

theorem exact_upper {c D : ℝ} (hc : 0 ≤ c) (hub : RobustBound r c D) (_hL : 0 ≤ L) :
    complexity 0 r L ≤ ENNReal.ofReal (D * scale (L ^ 2)) := by
  refine iSup_le fun d => ?_
  obtain ⟨P,hP⟩ := hub (d+1) (L^2) 0 (sq_nonneg _) le_rfl (by unfold tolerance; positivity)
  have hacc : Accurate P L 0 := by
    intro f hf
    obtain ⟨hterm,hmap,_⟩ := hP f (hf.observed le_rfl le_rfl)
    exact ⟨hterm, hmap.symm ▸ TVLe.refl _⟩
  refine iInf_le_of_le P (iInf_le_of_le hacc ?_)
  exact iSup_le fun f => iSup_le fun hf => (hP f (hf.observed le_rfl le_rfl)).2.2

/-- Precise reduction. Its two hypotheses are separate mathematical obligations. -/
theorem sharpOrder_of_lower_robust (hl : ∀ ε : ℝ, 0 ≤ ε → ε < 1 → LowerOrder ε)
    (hu : RobustTheorem) : SharpOrder := by
  refine ⟨hl, ?_, fun ε r L hε hr =>
    ⟨complexity_mono le_rfl hr, complexity_mono hε le_rfl⟩⟩
  intro r hr
  obtain ⟨c,D,hc,hD,hR⟩ := hu r hr
  refine ⟨2*D, D, by positivity, hD, ?_, fun L hL => exact_upper hc.le hR hL⟩
  filter_upwards [eventually_ge_atTop 1] with L hL
  refine (exact_upper hc.le hR (by linarith : 0 ≤ L)).trans (ENNReal.ofReal_mono ?_)
  linarith [mul_le_mul_of_nonneg_left (scale_sq_le hL) hD.le]

end GaussianTilts
