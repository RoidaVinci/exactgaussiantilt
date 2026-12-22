module

public import GaussianTilts.Additional
public import GaussianTilts.MissResults
public import GaussianTilts.PaperResultsProof

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

variable {d b : ℕ} {L ε δ a : ℝ} {R : Fin d → ℝ → ℝ}

theorem rounded_mono (L : ℝ) (h : ε ≤ δ) :
    roundedSampling δ L ≤ roundedSampling ε L := by
  unfold roundedSampling
  refine iSup_mono fun _ => iSup_mono fun _ => iInf_mono fun _ =>
    iInf_mono fun _ => iInf_mono fun _ => le_sInf ?_
  intro B hb
  obtain ⟨A,ha⟩ := hb
  refine sInf_le ⟨A,?_⟩
  intro f hf h₀
  obtain ⟨y,N,hy,hN,ht,hv,hc⟩ := ha f hf h₀
  exact ⟨y,N,hy,hN,ht,fun s hs => (hv s hs).trans h,hc⟩

theorem rounded_fixed_upper (hd : 0 < d) (hL : 0 ≤ L) (hR : ∀ i, Nearest b (R i)) :
    roundedBest R ε L ≤ sampling ε 1 L := by
  unfold sampling
  refine le_iSup_of_le d (le_iSup_of_le hd (le_sInf ?_))
  intro B hb
  obtain ⟨A,hA⟩ := hb
  exact sInf_le ⟨post A R (round_measurable hR),fun f hf _ =>
    post_solves (round_measurable hR) ((lip_iff hL).mp hf) (hA f hf)⟩

theorem leading_half : ENNReal.ofReal (1/8) < leading (1/2) := by
  have h₁ : 1 ≤ √(π/2) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have h₂ : (3:ℝ)/10 ≤ Real.log (1/(1/2+1/(1+4))) := by
    exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have he : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  unfold leading
  refine lt_of_lt_of_le ?_ (le_iSup_of_le (4:ℝ) (le_iSup_of_le (by norm_num : (0:ℝ) < 4)
    le_rfl))
  rw [he,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
  linarith [mul_le_mul h₁ h₂ (by norm_num) (Real.sqrt_nonneg _)]

theorem leading_eventually (ha : 0 ≤ a) (he : 0 ≤ ε) (h : ENNReal.ofReal a < leading ε) :
    ∀ᶠ L : ℝ in atTop, ENNReal.ofReal (a*L*Real.exp (L^2/8)) < roundedSampling ε L := by
  filter_upwards [eventually_lt_of_lt_liminf (h.trans_le (leading_rounded he))] with L hL
  rw [mul_assoc,ENNReal.ofReal_mul ha]
  exact ENNReal.mul_lt_of_lt_div hL

theorem bits_needed {w : ℕ} (hd : 0 < d) (hL : 1 ≤ L)
    (he : 0 < ε) (he' : ε < 1/160000)
    (h : (1/160000) * min 1 (L * √d / (2:ℝ)^w) ≤ ε) :
    Real.log (L*√d/(160000*ε)) / Real.log 2 ≤ w := by
  have hl : 0 < L := by linarith
  have h₁ : L*√d / (2:ℝ)^w ≤ 160000*ε := by
    rcases le_total (L*√d / (2:ℝ)^w) 1 with h₁ | h₁
    · rw [min_eq_right h₁] at h
      linarith
    · rw [min_eq_left h₁] at h
      linarith
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),← Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h₁
  linarith

end GaussianTilts.Miss

namespace GaussianTilts.Paper
open Miss

theorem roundedOrder : RoundedOrderClaim := by
  constructor
  · filter_upwards [leading_eventually (by norm_num) le_rfl
      (numeric_four.trans_le leading_four),eventually_ge_atTop (0:ℝ)] with L h hL
    exact ⟨h,rounded_le_real 0 hL⟩
  obtain ⟨C,_,hC,_,hc,_⟩ := theorem1.2.1 1 le_rfl
  refine ⟨C,hC,?_⟩
  filter_upwards [leading_eventually (by norm_num) (by norm_num) leading_half,hc,
    eventually_ge_atTop (0:ℝ)] with L h h' hL
  intro ε he hu
  refine ⟨h.le.trans (rounded_mono L hu),?_⟩
  intro d b hd R hR
  exact (rounded_fixed_upper hd hL hR).trans
    (((theorem1.2.2 ε 1 L he le_rfl hL).2).trans h')

theorem wordLower : WordLowerClaim := by
  intro d b w L ε hd hL he he' R hR Q Y _ _ decode report reply _ hfin A hA
  let i : Fin d := ⟨0,hd⟩
  choose S hs hq using hfin
  have hM : 1 ≤ (2:ℕ)^w := one_le_pow₀ (by norm_num)
  obtain ⟨f,hf,hzero⟩ := sparse_witness i hL hM
    (fun j => finite_sparse hM (S j) (hs j))
  have hf₀ : f 0 = 0 := hf.vanish 0 (by simp)
  have hl : 0 ≤ L := by linarith
  have h₀ : Lip L (fun _ : E d => 0) := (lip_iff hl).mpr (input_zero _ _)
  have heq : f ∘ decode = (fun _ : E d => 0) ∘ decode :=
    funext fun q => hzero _ (fun j => Or.inr (hq j q))
  have hp := hA f hf.lip hf₀
  rw [heq] at hp
  obtain ⟨y,N,_,_,hy,hy',_⟩ := hA _ h₀ rfl
  obtain ⟨z,m,_,_,hz,hz',_⟩ := hp
  have hmap : A.μ.map y = A.μ.map z := by
    apply Measure.map_congr
    filter_upwards [hy,hz] with t ht hu
    exact (ht.unique hu).2
  rw [← hmap] at hz'
  have h₁ := (abs_le.mp (hy' (positive i) (positive_ms i))).2
  have h₂ := (abs_le.mp (hz' (positive i) (positive_ms i))).1
  have hh := positive_gain hR hl (by positivity) hf
  push_cast at hh
  apply bits_needed hd hL he he'
  linarith

end GaussianTilts.Paper
