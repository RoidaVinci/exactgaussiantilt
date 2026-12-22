module

public import GaussianTilts.GrowingSpec
public import GaussianTilts.MissJointResults
public import GaussianTilts.CappedProof
public import GaussianTilts.PaperTranscript

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

theorem growingScale_pos {L r : ℝ} (hL : 4 ≤ L) (hr : 1 ≤ r) : 0 < growingScale L r := by
  have : 0 < L := by linarith
  have : 0 < r := by linarith
  unfold growingScale
  positivity

/-- The cap is below (70). Any exact run whose strict tail were uniformly
small would give a capped sampler by using the same random tape. -/
theorem growingTail : GrowingTailClaim := by
  intro L k hL hk hu
  let a := (1/(2:ℝ)^17)*growingScale L k
  let ε := Real.exp (-(15*Real.log 2)*k)
  have hsc := growingScale_pos hL (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have ha : 0 < a := by unfold a; positivity
  have hnot : ¬ FitsCap ⌊a⌋₊ ε L := by
    intro hfit
    have h := jointLower _ _ _ _ hL hk hu le_rfl hfit
    have h' : (1/(2:ℝ)^16)*growingScale L k ≤ a := by
      unfold growingScale
      rw [← mul_assoc, ← mul_assoc]
      exact h.trans (Nat.floor_le ha.le)
    unfold a at h'
    linarith
  by_contra! h
  apply hnot
  intro d hd
  obtain ⟨A,hA,hbad⟩ := h d hd
  refine ⟨A.cut ⌊a⌋₊ 0,A.cut_capped _ _,fun f hf => ?_⟩
  obtain ⟨y,N,hy,hN,ht,htail⟩ := hbad f hf
  obtain ⟨z,M,_,_,hz,hex,_⟩ := hA f hf
  have he : Exact f (A.μ.map y) := by
    have hl : A.μ.map y = A.μ.map z := Measure.map_congr (by
      filter_upwards [ht,hz] with t ht' hz'
      exact (ht'.unique hz').2)
    rwa [hl]
  have hb : A.μ.real {t | ⌊a⌋₊ < N t} ≤ ε := by
    refine le_trans (measureReal_mono ?_) htail
    intro t hmem
    exact (Nat.floor_lt ha.le).mp hmem
  obtain ⟨u,C,hu',hC,hrun,htv,_⟩ := Algorithm.cut_exact hy hN ht he hb (by norm_num : (0:ℝ) ≤ 1)
  exact ⟨u,C,hu',hC,hrun,htv,le_top⟩

end GaussianTilts.Paper
