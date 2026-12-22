module

public import GaussianTilts.MissFinite
public import GaussianTilts.MissPost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

variable {b d : ℕ} {R : Fin d → ℝ → ℝ} {L h t r a ε δ : ℝ}

/-- The lower bound holds for every fixed precision and independent of the
actual rounding rule at ties. -/
theorem finite_best (hd : 0 < d) (hR : ∀ i, Nearest b (R i))
    (hL : 0 < L) (ha : 0 < a) (hh : L/4 ≤ h) (hh' : h ≤ 3*L/4)
    (hr : √d + a + 2*L ≤ r) (ht : h/2 ≤ t) (hc : t*r ≤ h*(√d-a))
    (hb : BoundAt t δ) :
    ENNReal.ofReal (-Real.log (loss L h a ε δ) / tail t) ≤ roundedBest R ε L := by
  refine le_sInf fun B hB => ?_
  obtain ⟨A,hA⟩ := hB
  have hw (f : Space d → ℝ) (hf : IsInput L f) (h0 : f 0 = 0) :=
    (hA f ((lip_iff hL.le).mpr hf) h0).simulate zero_lt_one
  have hz := hw _ (input_zero d L) rfl
  exact (finite_policy A.policy hd hR hL ha hh hh' hr ht hc hb hz.1
    (fun f hf h0 => (hw f hf h0).2.1)).trans hz.2.2

theorem finite_rounded (hL : 0 < L) (ha : 0 < a) (hh : L/4 ≤ h) (hh' : h ≤ 3*L/4)
    (ht : h/2 ≤ t) (ht' : t < h) (hb : BoundAt t δ) :
    ENNReal.ofReal (-Real.log (loss L h a ε δ) / tail t) ≤ roundedSampling ε L := by
  obtain ⟨n,hn⟩ := exists_cap_dimension ht' a (2*L)
  unfold roundedSampling
  refine le_iSup_of_le (n+1) (le_iSup_of_le (Nat.succ_pos _) ?_)
  exact le_iInf fun _ => le_iInf fun _ => le_iInf fun hR =>
    finite_best (Nat.succ_pos _) hR hL ha hh hh' le_rfl ht hn hb

end GaussianTilts.Miss
