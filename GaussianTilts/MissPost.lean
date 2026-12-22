module

public import GaussianTilts.MissRounding
public import GaussianTilts.PaperMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

/-! Rounding a real-valued output never requires additional calls. -/

variable {b d : ℕ} {L ε : ℝ} {R : Fin d → ℝ → ℝ} {f : E d → ℝ}

def post (A : Algorithm (E d) (E d)) (R : Fin d → ℝ → ℝ)
    (hR : Measurable (roundCoordinates R)) : Algorithm (E d) (E d) where
  Ω := A.Ω
  μ := A.μ
  action n t := Sum.map id (roundCoordinates R) (A.action n t)
  valid n := (measurable_id.sumMap hR).comp (A.valid n)

theorem post_report {A : Algorithm (E d) (E d)} (hR : Measurable (roundCoordinates R))
    {z : A.Ω} {x : E d} {n : ℕ} (hx : A.EndsAt f z x n) :
    (post A R hR).EndsAt f z (roundCoordinates R x) n := by
  obtain ⟨q,hq,he⟩ := hx
  exact ⟨q,fun i => congrArg (Sum.map id (roundCoordinates R)) (hq i),
    congrArg (Sum.map id (roundCoordinates R)) he⟩

theorem post_solves {A : Algorithm (E d) (E d)} (hR : Measurable (roundCoordinates R))
    (hf : IsInput L f) {B : ℝ≥0∞} (h : A.Solves f 1 B (TV f ε)) :
    (post A R hR).Solves f 1 B (roundedTV R ε f) := by
  obtain ⟨y,N,hy,hN,ht,he,hc⟩ := h
  refine ⟨roundCoordinates R ∘ y,N,hR.comp hy,hN,
    ht.mono (fun _ h => post_report hR h),?_,hc⟩
  change roundedTV R ε f (A.μ.map (roundCoordinates R ∘ y))
  rw [← Measure.map_map hR hy]
  exact ((tv_iff hf).mp he).map hR

theorem rounded_le_real (ε : ℝ) (hL : 0 ≤ L) :
    roundedSampling ε L ≤ sampling ε 1 L := by
  obtain ⟨R,hR⟩ := nearest_exists 0
  unfold roundedSampling sampling
  refine iSup_le fun d => iSup_le fun hd => le_iSup_of_le d (le_iSup_of_le hd ?_)
  let W := fun _ : Fin d => R
  have hw : ∀ i, Nearest 0 (W i) := fun _ => hR
  refine iInf_le_of_le 0 (iInf_le_of_le W (iInf_le_of_le hw ?_))
  refine le_sInf fun B hB => ?_
  obtain ⟨A,hA⟩ := hB
  exact sInf_le ⟨post A W (round_measurable hw), fun f hf _ =>
    post_solves (round_measurable hw) ((lip_iff hL).mp hf) (hA f hf)⟩

end GaussianTilts.Miss
