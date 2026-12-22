module
public import GaussianTilts.BalancedReindex

@[expose] public section

/-! Eight equal angular sectors, with exact rational enclosures obtained by halving the angle. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Finset
set_option maxHeartbeats 550000

def sectors (d : ℕ) := 16 * ⌈32 * √(d:ℝ)⌉₊

theorem sector_count (d : ℕ) : intervals d = 8 * sectors d := by
  unfold intervals sectors
  omega

theorem sectors_pos (hd : 0 < d) : 0 < sectors d := by
  have h := intervals_pos hd
  rw [sector_count] at h
  omega

def joinSector (d : ℕ) : Fin 8 × Fin (sectors d) ≃ Fin (intervals d) :=
  finProdFinEquiv.trans (finCongr (sector_count d).symm)

def sector (j : Fin (intervals d)) := ((joinSector d).symm j).1

theorem sector_average (hd : 0 < d) (B : Fin 8 → ℝ) :
    (𝔼 j : Fin (intervals d), B (sector j)) = 𝔼 i, B i := by
  let : NeZero (sectors d) := ⟨(sectors_pos hd).ne'⟩
  rw [← Fintype.expect_equiv (joinSector d) (fun p => B p.1) (fun j => B (sector j))
    (fun p => by simp [sector]),← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]

theorem sector_interval (hd : 0 < d) (j : Fin (intervals d)) :
    ((sector j).val:ℝ) * π / 16 ≤ angle d 0 j ∧
      angle d 0 j ≤ ((sector j).val+1:ℝ) * π / 16 := by
  obtain ⟨⟨i,k⟩,rfl⟩ := (joinSector d).surjective j
  have hi : (joinSector d (i,k)).val = k.val + sectors d * i.val := rfl
  simp only [sector,Equiv.symm_apply_apply,angle,width,pow_zero,mul_one,hi]
  have h₀ : 0 < (intervals d:ℝ) := by exact_mod_cast intervals_pos hd
  have h₁ : (k.val:ℝ)+1 ≤ sectors d := by exact_mod_cast k.isLt
  have h₂ : (intervals d:ℝ) = 8 * sectors d := by exact_mod_cast sector_count d
  have h₃ : 0 < (sectors d:ℝ) := by exact_mod_cast sectors_pos hd
  push_cast
  rw [h₂]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]

def cosCap (i : Fin 8) : ℝ := ![1,0.981,0.924,0.832,0.708,0.556,0.383,0.196] i

theorem cos_half {x y a b u v : ℝ} (hy : 2*x = y) (ha : a ≤ cos y) (hb : cos y ≤ b)
    (hx : 0 ≤ x) (hx' : x ≤ π / 2) (hu : 2*u^2 ≤ a+1) (hv : b+1 ≤ 2*v^2)
    (hv' : 0 ≤ v) : u ≤ cos x ∧ cos x ≤ v := by
  have he : cos y = 2*cos x^2-1 := by rw [← hy,cos_two_mul]
  have hc := cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith [pi_pos],hx'⟩)
  exact ⟨le_of_sq_le_sq (by linarith) hc,le_of_sq_le_sq (by linarith) hv'⟩

theorem cos_enclosure (i : Fin 8) : cos ((i.val:ℝ)*π/16) ≤ cosCap i := by
  have hi : 0 < π := pi_pos
  have h₄ : 0.7071 ≤ cos (4*π/16) ∧ cos (4*π/16) ≤ 0.7072 := by
    apply cos_half (y := π/2) (a := 0) (b := 0) <;> linarith [cos_pi_div_two]
  have h₂ : 0.9238 ≤ cos (2*π/16) ∧ cos (2*π/16) ≤ 0.924 := by
    apply cos_half _ h₄.1 h₄.2 <;> linarith
  have h₆ : 0.3826 ≤ cos (6*π/16) ∧ cos (6*π/16) ≤ 0.383 := by
    have h : cos (12*π/16) = -cos (4*π/16) := by
      rw [show 12*π/16 = π - 4*π/16 by ring,cos_pi_sub]
    apply cos_half (y := 12*π/16) (a := -0.7072) (b := -0.7071) <;> linarith [h₄.1,h₄.2]
  have h₁ : 0 ≤ cos (1*π/16) ∧ cos (1*π/16) ≤ 0.981 := by
    apply cos_half _ h₂.1 h₂.2 <;> linarith
  have h₃ : 0 ≤ cos (3*π/16) ∧ cos (3*π/16) ≤ 0.832 := by
    apply cos_half _ h₆.1 h₆.2 <;> linarith
  have h₅ : 0 ≤ cos (5*π/16) ∧ cos (5*π/16) ≤ 0.556 := by
    have h : cos (10*π/16) = -cos (6*π/16) := by
      rw [show 10*π/16 = π - 6*π/16 by ring,cos_pi_sub]
    apply cos_half (y := 10*π/16) (a := -0.383) (b := -0.3826) <;> linarith [h₆.1,h₆.2]
  have h₇ : 0 ≤ cos (7*π/16) ∧ cos (7*π/16) ≤ 0.196 := by
    have h : cos (14*π/16) = -cos (2*π/16) := by
      rw [show 14*π/16 = π - 2*π/16 by ring,cos_pi_sub]
    apply cos_half (y := 14*π/16) (a := -0.924) (b := -0.9238) <;> linarith [h₂.1,h₂.2]
  fin_cases i <;> norm_num [cosCap] at * <;> linarith

theorem sector_bounds (hd : 0 < d) (j : Fin (intervals d)) :
    (0 ≤ cos (angle d 0 j) ∧ cos (angle d 0 j) ≤ cosCap (sector j)) ∧
    (0 ≤ sin (angle d 0 j) ∧ sin (angle d 0 j) ≤ cosCap (Fin.rev (sector j))) := by
  obtain ⟨h₁,h₂⟩ := sector_interval hd j
  have hc : ((sector j).val:ℝ) + 1 ≤ 8 := by exact_mod_cast (sector j).isLt
  have hb : 0 ≤ angle d 0 j := le_trans (by positivity) h₁
  have he : angle d 0 j ≤ π/2 := h₂.trans (by nlinarith [pi_pos])
  have hp : (((sector j).rev.val:ℝ) + (sector j).val + 1) = 8 := by
    exact_mod_cast (show (sector j).rev.val + (sector j).val + 1 = 8 by
      rw [Fin.val_rev]; omega)
  refine ⟨⟨cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],he⟩,
    (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) h₁).trans
      (cos_enclosure _)⟩,sin_nonneg_of_nonneg_of_le_pi hb (by linarith [pi_pos]),?_⟩
  rw [← cos_pi_div_two_sub]
  refine le_trans ?_ (cos_enclosure _)
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  linarith [congrArg (fun x : ℝ => x * π) hp]

end GaussianTilts.Paper.Balanced.Wrapper
