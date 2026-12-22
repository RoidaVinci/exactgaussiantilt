module

public import GaussianTilts.MissWordLog

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper

open Miss.Word

/-- Finite signed dyadic inputs and replies, with a uniform error budget,
a bounded output code and a cap on the number of oracle calls. -/
theorem externalWord : ExternalWordClaim := by
  intro r hr
  obtain ⟨K,D,hK,hD,hgrid⟩ := integerGrid.2 r hr
  refine ⟨64+3*K,4*D+1,by positivity,by positivity,?_⟩
  intro d B ε hd _ he hu
  obtain ⟨n,hn,hg⟩ := hgrid d (√(B:ℝ)) (ε/2) hd (by positivity) (by positivity) (by linarith)
  let u := radius d B ε
  let N := replyRange d B u * 2^n
  have hs := scale_one B
  have hc : 0 < D * wordScale B := mul_pos hD (by linarith)
  have hc' : D * wordScale B ≤ (4*D+1) * wordScale B :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hG : Grid d n (√(B:ℝ)) r (D * wordScale B) (ε/2) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg B)] at hg
    rw [wordScale,← mul_assoc]
    exact hg
  obtain ⟨h₁,h₂,h₃⟩ := all_capacities he hu d B n
  refine ⟨n,u*2^n,N,whole d B ε+n,maxCalls (D * wordScale B) ε r,
    Nat.le_add_left _ _,h₁,h₂,fun _ hL hB => word_log hK hd he hu hn hL hB,
    calls_bound hr hD he hu B,fun _ hf hf₀ => table_exists n u hf hf₀,?_⟩
  intro b R hR
  exact ⟨(u+1)*2^b,h₃ b,implement hr he hc hc' hG hR N⟩

end GaussianTilts.Paper
