module

public import GaussianTilts.MissStrip

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

variable {d M : ℕ} {L η : ℝ} {A : Fin d → Set ℝ}

theorem finite_sparse (hM : 1 ≤ M) (S : Finset ℝ) (hs : S.card ≤ M) :
    Sparse (insert 0 (↑S : Set ℝ)) M := by
  classical
  refine ⟨⟨0,Or.inl rfl⟩,insert 0 S,?_,?_⟩
  · have := Finset.card_insert_le 0 S
    omega
  · intro a ha _ _
    simpa only [Finset.mem_insert, Finset.mem_coe, Set.mem_insert_iff] using ha

def lattice (M : ℕ) : Set ℝ := {a | ∃ k : ℤ, a = (k:ℝ) / M}

theorem lattice_sparse (hM : 1 ≤ M) : Sparse (lattice M) M := by
  classical
  let I := Finset.Icc (M:ℤ) (2*(M:ℤ))
  let K := I.image (fun k : ℤ => (k:ℝ)/M)
  refine ⟨⟨0,0,by simp⟩,K,?_,?_⟩
  · apply le_trans Finset.card_image_le
    unfold I
    rw [Int.card_Icc]
    omega
  · rintro a ⟨k,rfl⟩ hlo hhi
    have hm : (0:ℝ) < M := by positivity
    have he : spacing M * M = 1/8 := by
      unfold spacing
      field_simp
    rw [lt_div_iff₀ hm, sub_mul, he] at hlo
    rw [div_lt_iff₀ hm, add_mul, he] at hhi
    have h1 : (M:ℤ)-1 < k := by
      exact_mod_cast (show (M:ℝ)-1 < k by linarith)
    have h2 : k < 2*(M:ℤ)+1 := by
      exact_mod_cast (show (k:ℝ) < 2*(M:ℝ)+1 by linarith)
    exact Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩

/-- A nonnegative unit-height perturbation supported on the detectable side of
one coordinate. The integral lower bound is against the untilted reference. -/
structure Witness (i : Fin d) (L θ : ℝ) (f : E d → ℝ) : Prop where
  lip : Lip L f
  bound : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  vanish : ∀ x, x i ≤ 1/2 → f x = 0
  mean : θ/11664 ≤ ∫ x, f x ∂gaussian d

theorem lip_measurable {f : E d → ℝ} (hL : 0 ≤ L) (hf : Lip L f) : Measurable f := by
  have h : LipschitzWith ⟨L,hL⟩ f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq,dist_eq_norm]
    exact hf x y
  exact h.continuous.measurable

def gap (A : Set ℝ) (δ z : ℝ) := min (Metric.infDist z A) δ

theorem gap_lip (A : Set ℝ) (δ z t : ℝ) : |gap A δ z - gap A δ t| ≤ |z-t| := by
  have h := ((Metric.lipschitz_infDist_pt A).min_const δ).dist_le_mul z t
  simpa only [gap,Real.dist_eq,NNReal.coe_one,one_mul] using h

theorem gap_nonneg (A : Set ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : 0 ≤ gap A δ x :=
  le_min Metric.infDist_nonneg hδ

def gapsSum (A : Fin d → Set ℝ) (δ : ℝ) (x : E d) :=
  ∑ i, gap (A i) δ (x i)

theorem gapsSum_lip (A : Fin d → Set ℝ) (δ : ℝ) : Lip (√d) (gapsSum A δ) := by
  intro x y
  unfold gapsSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin d, |x i-y i| := Finset.sum_le_sum fun _ _ => gap_lip _ _ _ _
    _ ≤ √d * ‖x-y‖ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1:ℝ))
        (fun i => |x i - y i|)
      simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_one,sq_abs] at h
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq]
      simpa only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs] using h

/-- Constrain an arbitrary small nonnegative signal to the detectable half-space. -/
def signal (i : Fin d) (h : E d → ℝ) (x : E d) :=
  min (max (x i - 1/2) 0) (h x)

theorem signal_lip (hL : 1 ≤ L) (i : Fin d) {h : E d → ℝ} (hh : Lip L h) :
    Lip L (signal i h) := by
  intro x y
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (hh x y))
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_sub_sub_cancel_right,← Real.dist_eq]
    have := PiLp.dist_apply_le x y i
    rw [dist_eq_norm x y] at this
    exact this.trans (le_mul_of_one_le_left (norm_nonneg _) hL)
  · rw [sub_self,abs_zero]
    exact mul_nonneg (zero_le_one.trans hL) (norm_nonneg _)

theorem signal_nonneg (i : Fin d) {h : E d → ℝ} (hh : ∀ x, 0 ≤ h x)
    (x : E d) : 0 ≤ signal i h x := le_min (le_max_right _ _) (hh _)

theorem signal_vanish (i : Fin d) {h : E d → ℝ} (hh : ∀ x, 0 ≤ h x)
    (x : E d) (hx : x i ≤ 1/2) : signal i h x = 0 := by
  rw [signal,max_eq_right (sub_nonpos.mpr hx),min_eq_left (hh x)]

theorem signal_strip (i : Fin d) {h : E d → ℝ} (hh : ∀ x, h x ≤ 1/2)
    (x : E d) (hx : x ∈ coordEvent i strip) : signal i h x = h x := by
  have : 1 ≤ x i := hx.1
  exact min_eq_right ((hh x).trans (le_max_of_le_left (by linarith)))

theorem bounded_integrable {f : E d → ℝ} (hL : 0 ≤ L) (hf : Lip L f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f (gaussian d) :=
  (integrable_const (1:ℝ)).mono' (lip_measurable hL hf).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [abs_of_nonneg (hb x).1] using (hb x).2)

theorem reply_witness (i : Fin d) (hL : 1 ≤ L) (hη : 0 ≤ η) :
    ∃ f, Witness i L (min 1 η) f ∧ ∀ x, |f x| ≤ η := by
  let c := min 1 η / 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1/2 := by unfold c; gcongr; exact min_le_left _ _
  let f := signal i (fun _ => c)
  have hl : Lip L f := signal_lip hL i fun _ _ => by
    rw [sub_self,abs_zero]
    exact mul_nonneg (zero_le_one.trans hL) (norm_nonneg _)
  have hb (x : E d) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨signal_nonneg i (fun _ => hc) x, (min_le_right _ _).trans (by linarith)⟩
  refine ⟨f,⟨hl,hb,signal_vanish i (fun _ => hc),?_⟩,?_⟩
  · have hm := ms_coord i ms_strip
    have h := integral_mono (μ := gaussian d)
      ((integrable_const c).indicator hm) (bounded_integrable (zero_le_one.trans hL) hl hb)
      (fun x => by
        by_cases hx : x ∈ coordEvent i strip
        · rw [indicator_of_mem hx]
          exact (signal_strip i (fun _ => hc') x hx).symm.le
        · rw [indicator_of_notMem hx]
          exact (hb x).1)
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,coordProb i ms_strip] at h
    apply le_trans _ h
    have := mul_le_mul_of_nonneg_right strip_lower hc
    unfold c at *
    linarith [show 0 ≤ min 1 η by positivity]
  · intro x
    rw [abs_of_nonneg (hb x).1]
    exact (min_le_right _ c).trans ((half_le_self (show 0 ≤ min 1 η by positivity)).trans
      (min_le_right _ _))

end GaussianTilts.Miss
