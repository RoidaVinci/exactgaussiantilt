module

public import GaussianTilts.MissEvent
public import GaussianTilts.PaperTranscript

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

variable {Q : Type} [MeasurableSpace Q] {d b M : ℕ} {i : Fin d} {R : Fin d → ℝ → ℝ}
    {A : Algorithm Q (E d)} {decode : Q → E d} {L ε θ η : ℝ} {f : E d → ℝ}

/-- The same query answers give the same output, even with no moment bound. -/
theorem common_answers
    {g : Q → ℝ} (hR : ∀ j, Nearest b (R j)) (hL : 0 ≤ L)
    (hθ : 0 ≤ θ) (hf : Witness i L θ f)
    (hz : A.Solves g 1 ⊤ (roundedTV R ε (fun _ => 0)))
    (hp : A.Solves g 1 ⊤ (roundedTV R ε f)) :
    (1/160000) * θ ≤ ε := by
  obtain ⟨y,N,_,_,hy,he,_⟩ := hz
  obtain ⟨z,K,_,_,hz,hg,_⟩ := hp
  have hmap : A.μ.map y = A.μ.map z := by
    apply Measure.map_congr
    filter_upwards [hy,hz] with t ht hu
    exact (ht.unique hu).2
  rw [← hmap] at hg
  have h₁ := (abs_le.mp (he (positive i) (positive_ms i))).2
  have h₂ := (abs_le.mp (hg (positive i) (positive_ms i))).1
  linarith [positive_gain hR hL hθ hf]

theorem null_answers (hL : 1 ≤ L) (hη : 0 ≤ η)
    (hA : tableAccuracy A decode R L ε η) :
    A.Solves (fun _ => 0) 1 ⊤ (roundedTV R ε (fun _ => 0)) := by
  refine hA (fun _ => 0) ?_ rfl (fun _ => 0) measurable_const
    (fun _ => by simpa using hη)
  intro x y
  rw [sub_self,abs_zero]
  exact mul_nonneg (zero_le_one.trans hL) (norm_nonneg _)

theorem sparse_precision (i : Fin d) (hR : ∀ j, Nearest b (R j)) (hL : 1 ≤ L)
    (hM : 1 ≤ M) {S : Fin d → Set ℝ} (hS : ∀ j, Sparse (S j) M)
    (hq : ∀ q j, decode q j ∈ S j)
    (hA : tableAccuracy A decode R L ε 0) :
    (1/160000) * min 1 (L * √d / M) ≤ ε := by
  have hL' := zero_le_one.trans hL
  obtain ⟨f,hf,hzero⟩ := sparse_witness i hL hM hS
  have hf₀ : f 0 = 0 := hf.vanish 0 (by simp)
  have hp := hA f hf.lip hf₀ f (lip_measurable hL' hf.lip) (by simp)
  have he : f ∘ decode = fun _ => 0 := funext fun q => hzero _ (hq q)
  rw [he] at hp
  exact common_answers hR hL' (by positivity) hf (null_answers hL le_rfl hA) hp

theorem reply_precision (i : Fin d) (hR : ∀ j, Nearest b (R j)) (hL : 1 ≤ L)
    (hη : 0 ≤ η) (hA : tableAccuracy A decode R L ε η) :
    (1/160000) * min 1 η ≤ ε := by
  obtain ⟨f,hf,hsize⟩ := reply_witness i hL hη
  have hf₀ : f 0 = 0 := hf.vanish 0 (by simp)
  have hp := hA f hf.lip hf₀ (fun _ => 0) measurable_const
    (fun x => by simpa using hsize x)
  exact common_answers hR (zero_le_one.trans hL) (by positivity) hf
    (null_answers hL hη hA) hp

end GaussianTilts.Miss

namespace GaussianTilts.Paper
open Miss

/-- External precision lower bounds for coordinate alphabets, dyadic grids,
and fixed inaccurate replies. Query count is unrestricted in all three cases. -/
theorem externalPrecision : ExternalPrecisionClaim := by
  intro d b L ε hd hL R hR Q _ A decode
  let i : Fin d := ⟨0,hd⟩
  refine ⟨?_,?_,fun _ hη ha => reply_precision i hR hL hη ha⟩
  · intro M hM hfin ha
    choose S hs hq using hfin
    exact sparse_precision i hR hL hM (fun j => finite_sparse hM (S j) (hs j))
      (fun q j => Or.inr (hq j q)) ha
  · intro t hgrid ha
    have hM : 1 ≤ (2:ℕ)^t := one_le_pow₀ (by norm_num)
    have hq (q : Q) (j : Fin d) : decode q j ∈ lattice ((2:ℕ)^t) := by
      obtain ⟨k,hk⟩ := hgrid q j
      exact ⟨k,by simpa using hk⟩
    have h := sparse_precision i hR hL hM (fun _ => lattice_sparse hM) hq ha
    push_cast at h
    rw [show L * (1/(2:ℝ)^t) * √d = L * √d / (2:ℝ)^t by ring]
    exact h

end GaussianTilts.Paper
