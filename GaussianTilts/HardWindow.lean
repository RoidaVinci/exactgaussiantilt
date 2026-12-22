module

public import GaussianTilts.HardNormalizer
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

theorem width_pos {z : ℂ} (hz : 0 < z.re) : 0 < (width z).re := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have ht := Complex.normSq_pos.mpr hn
  have hb := beta_pos
  simp [width,Complex.div_re,Complex.mul_re,Complex.mul_im]
  positivity

theorem analyticZ_diff {S : Set ℂ} (hS : ∀ z ∈ S, 0 < z.re) :
    DifferentiableOn ℂ analyticZ S := by
  have hn : ∀ z ∈ S, z ≠ 0 := fun z h => by
    have hp := hS z h
    exact fun he => by simp [he] at hp
  have hw : DifferentiableOn ℂ width S := by
    unfold width
    fun_prop (disch := exact hn _ ‹_›)
  have hl := DifferentiableOn.clog hw (fun z hz => Complex.mem_slitPlane_iff.mpr (Or.inl
    (width_pos (hS z hz))))
  have hw' : ∀ z ∈ S, width z ≠ 0 := fun z h => by
    have hp := width_pos (hS z h)
    exact fun he => by simp [he] at hp
  have divd : DifferentiableOn ℂ (fun z => -(9*(π:ℂ)/2)/width z) S :=
    DifferentiableOn.div (differentiableOn_const _) hw hw'
  exact differentiableOn_const _ |>.add
    (((divd.sub (hl.div_const 2)).cexp).const_mul _)

theorem analyticZ_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ window, ‖analyticZ z‖ ≤ M := by
  have hc : closure window ⊆ {z : ℂ | 1/1000000 ≤ z.re} :=
    closure_minimal (fun _ h => h.1.le) (isClosed_le continuous_const Complex.continuous_re)
  have hd := analyticZ_diff (S := closure window)
    (fun z hz => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/1000000) (hc hz))
  have hb : Bornology.IsBounded window :=
    (isBounded_ball (x := (0:ℂ)) (r := 5)).subset fun z hz => by
      rw [mem_ball,dist_zero_right]
      exact hz.2
  have hk : IsCompact (closure window) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩
  obtain ⟨z,_,hmax⟩ := hk.exists_isMaxOn ⟨_,subset_closure root_window⟩ hd.continuousOn.norm
  exact ⟨max 1 ‖analyticZ z‖,le_max_left _ _, fun _ hw =>
    le_trans (hmax (subset_closure hw)) (le_max_right _ _)⟩

def response (v p : ℝ) := 1/2 + v / normal p

theorem response_cont (v : ℝ) {p : ℝ} (hp : 0 < p) : ContinuousAt (response v) p :=
  continuousAt_const.add (continuousAt_const.div (normal_cont hp) (normal_pos hp).ne')

theorem response_eq (v : ℝ) {q : ℝ} (hq : 0 < q) :
    analyticZ q * ((response v q⁻¹:ℂ) - 1/2) = v := by
  have hp := normal_pos (inv_pos.mpr hq)
  rw [analyticZ_real hq,response]
  push_cast
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

end GaussianTilts.Paper.Hard
