module

public import GaussianTilts.SignsPrefix

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

variable {m w : ℕ} {B : ℤ}

theorem average_cut {c : ℕ} (h : c < 2^w) (a b : ℝ) :
    (𝔼 i : Fin (2^w), if i.val < c then a else b) =
      mix a b (c/(2:ℝ)^w) := by
  let j : Fin (2^w) := ⟨c,h⟩
  have he : Finset.univ.filter (fun i : Fin (2^w) => i.val < c) = Finset.Iio j := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    rfl
  have hid (i : Fin (2^w)) : (if i.val < c then a else b) =
      (if i.val < c then (1:ℝ) else 0)*(a-b)+b := by
    by_cases hi : i.val < c <;> simp [hi]
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [hid]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_boole,he,Fin.card_Iio,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  change ((c:ℝ)*(a-b)+(2:ℝ)^w*b)/2^w = _
  unfold mix
  field_simp
  ring

theorem discrete_bound (w t f : ℕ) (hf : 0 < f) :
    let c := 2^w * t / (t+f)
    c < 2^w ∧ |(c:ℝ)/2^w - t/((t:ℝ)+f)| ≤ 1/2^w := by
  let c := 2^w * t / (t+f)
  have hd : 0 < t+f := by omega
  have hu : c < 2^w := (Nat.div_lt_iff_lt_mul hd).mpr
    (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
  have hl : c * (t+f) ≤ 2^w * t := Nat.div_mul_le_self _ _
  have hc : 2^w * t < c * (t+f) + (t+f) := Nat.lt_div_mul_add hd
  have hl' : (c:ℝ)*(t+f) ≤ 2^w * (t:ℝ) := by exact_mod_cast hl
  have hc' : 2^w * (t:ℝ) < (c:ℝ)*(t+f)+(t+f:ℝ) := by exact_mod_cast hc
  refine ⟨hu,abs_le.mpr ⟨?_,?_⟩⟩
  · change -(1/2^w) ≤ (c:ℝ)/2^w - t/((t:ℝ)+f)
    field_simp
    linarith
  · change (c:ℝ)/2^w - t/((t:ℝ)+f) ≤ 1/2^w
    field_simp
    linarith

def threshold (w k : ℕ) (B x : ℤ) (d : Vector ℤ (m+1)) :=
  cutoff w B x (d 0) (rows (2*k) (Fin.tail d) 0)

theorem threshold_bound (hb : 0 < B) (w k : ℕ) (x : ℤ) (d : Vector ℤ (m+1)) :
    threshold w k B x d < 2^w ∧
      |(threshold w k B x d:ℝ)/2^w - branch k B x d| ≤ 1/2^w := by
  let R := rows (2*k) (Fin.tail d) 0
  have hf : 0 < ((mass B (x+d 0) R).toNat:ℝ) :=
    (total_pos hb _ _ _).trans_eq (cast_mass hb k (x+d 0) (Fin.tail d)).symm
  have hc := discrete_bound w (mass B (x-d 0) R).toNat (mass B (x+d 0) R).toNat
    (by exact_mod_cast hf)
  refine ⟨hc.1,?_⟩
  rw [branch,leftMass,rightMass,← cast_mass hb,← cast_mass hb]
  exact hc.2

theorem mix_change {a b a' b' r s D e : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ha' : |a'-a| ≤ D) (hb' : |b'-b| ≤ D)
    (hs : |r-s| ≤ e) : |mix a' b' r - mix a b s| ≤ D+e := by
  have h : |a-b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have hq : 0 ≤ 1-r := by linarith
  rw [show mix a' b' r - mix a b s = r*(a'-a)+(1-r)*(b'-b)+(r-s)*(a-b) by
    unfold mix;ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hq]
    linarith [mul_le_mul_of_nonneg_left ha' hr,mul_le_mul_of_nonneg_left hb' hq]
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans hs

end GaussianTilts.Paper.Signs
