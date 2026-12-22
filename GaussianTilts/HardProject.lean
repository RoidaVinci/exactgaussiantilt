module

public import GaussianTilts.HardRecord

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {m n : ℕ} {v : ℝ}

/-- Convert a projection experiment to actual paid value queries,
padding the hidden vector with zeros if more dimensions are available. -/
theorem projected (hv : 0 < v)
    (hprob : ∀ m : ℕ, ∀ x : E m, hidden x →
      mass (family x) (event m) = response v (‖x‖^2))
    (hreg : ∀ m : ℕ, ∀ x : E m, hidden x → Regular (family x)) :
    ProjectionLower := by
  obtain ⟨c,C,K,hc,hC,hK,hs⟩ := separation hv
  refine ⟨hreg,c,C,2*(K+2),hc,hC,by omega,fun n m hn hm A ha => ?_⟩
  have hd : dim (K*n) n ≤ m := by
    unfold dim
    rw [mul_assoc,add_mul] at hm
    omega
  obtain ⟨S,e,he,hf⟩ := sensors hd
  obtain ⟨x,hx,hsep⟩ := hs n hn _ (S.observed_reads A.policy n (event_m m))
    (S.observed_le A.policy n (event m))
  have hu : hidden (e x) := by rw [hidden,he]; exact hx
  have hg : Measurable (S.read x) := by
    rw [hf]
    exact (hreg _ _ hu).2.1.continuous.measurable
  obtain ⟨y,N,hy,hN,ht,hp⟩ := terminal_law ha hg (event_m m)
  rw [hf] at ht
  refine ⟨e x,hu,y,N,hy,hN,ht,?_⟩
  rw [hprob _ _ hu,he,← hp]
  exact hsep

theorem sameLaw {A : Algorithm (E m) (E m)} {f : E m → ℝ}
    {y z : A.Ω → E m} {N L : A.Ω → ℕ}
    (hy : ∀ᵐ t ∂A.μ, A.EndsAt f t (y t) (N t))
    (hz : ∀ᵐ t ∂A.μ, A.EndsAt f t (z t) (L t)) : A.μ.map y = A.μ.map z :=
  Measure.map_congr <| by
    filter_upwards [hy,hz] with t a b
    exact (a.unique b).2

theorem tail_of_lower (h : ProjectionLower) : ExactTailLower := by
  obtain ⟨_,c,C,D,hc,hC,hD,h⟩ := h
  refine ⟨c,C,D,hc,hC,hD, fun n m hn hm A ha => ?_⟩
  obtain ⟨v,hv,z,L,_,_,hz,hbad⟩ := h n m hn hm (A.cut n 0) (A.cut_capped n 0)
  obtain ⟨y₀,N₀,_,_,ht₀,hex,_⟩ := ha v hv
  refine ⟨v,hv,fun y N hy hN ht => ?_⟩
  have hcut : ∀ᵐ t ∂A.μ, (A.cut n 0).EndsAt (family v) t
      (if N t ≤ n then y t else 0) (min (N t) n) := ht.mono (fun _ he => he.cut _ _)
  have hm' : (A.cut n 0).μ.map z = A.μ.map (fun t => if N t ≤ n then y t else 0) :=
    sameLaw hz hcut
  rw [hm', ← hex _ (event_m m),sameLaw ht₀ ht] at hbad
  exact hbad.trans_le (A.cut_law n 0 y N hy hN _ (event_m m))

theorem fits_mono {n k : ℕ} {ε L : ℝ} (h : FitsCap n ε L) (hn : n ≤ k) :
    FitsCap k ε L := by
  intro d hd
  obtain ⟨A,hA,hf⟩ := h d hd
  refine ⟨A.cut k 0,A.cut_capped _ _,fun f hg => ?_⟩
  obtain ⟨y,N,hy,hN,he,ht,_⟩ := hf f hg
  refine ⟨y,N,hy,hN,?_,ht,le_top⟩
  filter_upwards [he] with t hh
  have hm := (hA.ends_le hh).trans hn
  simpa only [ite_eq_left hm,min_eq_left hm] using hh.cut k 0

theorem cap_of_lower (h : ProjectionLower) : LowerCap := by
  obtain ⟨hreg,c,C,D,hc,hC,_,hl⟩ := h
  have hc' : 0 < c*exp (-C) := by positivity
  refine ⟨1/(2*C),by positivity,min (c*exp (-C)) (c^2),by positivity,fun ε he he' n hn => ?_⟩
  have hlo (k : ℕ) (hk : 1 ≤ k) (h : FitsCap k ε 1) : c*exp (-C*k) < ε := by
    obtain ⟨A,hA,hf⟩ := h (D*k+1) (by omega)
    obtain ⟨v,hv,y,N,_,_,ht,hb⟩ := hl k (D*k) hk le_rfl A hA
    obtain ⟨z,L,_,_,hz,hTV,_⟩ := hf _ (hreg _ v hv).1
    rw [sameLaw ht hz] at hb
    exact hb.trans_le (hTV _ (event_m _))
  have hp : 1 ≤ n := by
    by_contra! hlt
    have h' := hlo 1 le_rfl (fits_mono hn hlt.le)
    rw [Nat.cast_one,mul_one] at h'
    exact (min_le_left _ _).not_gt (h'.trans_le he')
  have ht := Real.log_lt_log (by positivity) (hlo n hp hn)
  rw [log_mul hc.ne' (exp_pos _).ne',log_exp] at ht
  have h' := Real.log_le_log he (he'.trans (min_le_right _ _))
  rw [log_pow] at h'
  rw [log_div one_ne_zero he.ne', log_one,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  push_cast at h'
  linarith

end GaussianTilts.Paper.Hard
