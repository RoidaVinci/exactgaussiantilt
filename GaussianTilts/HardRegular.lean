module

public import GaussianTilts.HardJets

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

open scoped ContDiff
open Transport

variable {m : ℕ} {v : E m}

theorem family_eq (v : E m) (x : E (m+1)) :
    family v x = log (reward (x 0) (⟪join v 0,x⟫ - offset)) := by
  rw [inner_join,zero_mul,add_zero]
  rfl

theorem family_cont (v : E m) : ContDiff ℝ ∞ (family v) := by
  have hp : ContDiff ℝ ∞ (fun x : E (m+1) => x 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (m+1) => ℝ) 0).contDiff
  have hq : ContDiff ℝ ∞ (fun x : E (m+1) => ⟪join v 0,x⟫) :=
    (InnerProductSpace.toDual ℝ (E (m+1)) (join v 0)).contDiff
  rw [show family v = (fun x => log (reward (x 0) (⟪join v 0,x⟫-offset))) from
    funext (family_eq v)]
  refine ContDiff.log ?_ (fun _ => (reward_pos _ _).ne')
  have hs : ContDiff ℝ ∞ (fun x : E (m+1) => signal (x 0)) := signal_cont.comp hp
  unfold reward bump
  fun_prop

theorem family_line (v : E m) (x u : E (m+1)) :
    (fun t : ℝ => family v (x+t • u)) =
      line (x 0) (⟪join v 0,x⟫-offset) (u 0) ⟪join v 0,u⟫ := by
  funext t
  rw [family_eq,line,inner_add_right,real_inner_smul_right,
    add_sub_right_comm]
  rfl

theorem direction_bound (hv : hidden v) (u : E (m+1)) :
    |u 0| ≤ ‖u‖ ∧ |⟪join v 0,u⟫| ≤ ‖u‖ := by
  have h : ‖join v 0‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_join]
    linarith [hv.2]
  constructor
  · rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  · rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)

theorem family_regular (hv : hidden v) : Regular (family v) := by
  refine ⟨?_,family_cont v,?_,?_⟩
  · intro x y
    obtain ⟨ha,hb⟩ := direction_bound hv (x-y)
    have h := line_lip (y 0) (⟪join v 0,y⟫-offset) ha hb
    rw [← family_line v y (x-y)] at h
    simpa using h
  · refine ⟨|log (15/16)| + |log 72|,fun x => ?_⟩
    rw [family_eq]
    let s := x 0
    let t := ⟪join v 0,x⟫-offset
    apply abs_le.mpr
    have hl := Real.log_le_log (by norm_num) (reward_min s t)
    have hu := Real.log_le_log (reward_pos s t) (reward_max s t)
    change -_ ≤ log (reward s t) ∧ log (reward s t) ≤ _
    constructor <;> linarith [neg_abs_le (log (15/16)),le_abs_self (log 72),
      abs_nonneg (log (15/16)),abs_nonneg (log 72)]
  · intro x u
    obtain ⟨ha,hb⟩ := direction_bound hv u
    rw [family_line]
    have hd : ∀ s t a b, deriv (line s t a b) = lineD s t a b :=
      fun s t a b => funext fun z => (line_deriv _ _ _ _ z).deriv
    rw [hd,(line_deriv₂ _ _ _ _ _).deriv]
    exact lineDD_bound _ _ _ ha hb

end GaussianTilts.Paper.Hard
