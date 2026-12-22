module

public import GaussianTilts.LatencyUnit
public import GaussianTilts.Additional
public import GaussianTilts.CappedProof
public import GaussianTilts.HardResults

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper

namespace Tail

/-- The compiled transcript records the true number of queries, including
rejected trials. -/
theorem exponential : ExponentialSampler := by
  obtain ⟨C,hC,h⟩ := Latency.uniform_tail
  refine ⟨C,hC,?_⟩
  intro L hL d hd
  obtain ⟨P,hP⟩ := h L hL d hd
  refine ⟨readProgram P.asProgram,?_⟩
  intro f hf
  have hl := (lip_iff hL).mp hf
  obtain ⟨ht,he,hm⟩ := hP f hl
  refine ⟨P.out f,P.count f,P.out_measurable hl.measurable,P.count_measurable hl.measurable,
    ht.mono (fun _ h => readProgram_ends (Policy.runs_asProgram h)),?_,?_⟩
  · change Exact f (seedLaw.map (P.out f))
    rw [he]
    exact fun s _ => tilted_real_apply hl.integrable_exp s
  · change (∫⁻ t, ENNReal.ofReal (exp (P.count f t / exp (C*(1+L^2)))) ∂seedLaw) ≤ 2
    simp only [Latency.Rate.exponent,Latency.Bounded.xp,one_mul,div_eq_mul_inv,mul_comm] at hm ⊢
    exact hm

theorem cut_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℕ} {n : ℕ} {K ε : ℝ}
    (hN : Measurable N) (hK : 0 < K) (hε : 0 < ε)
    (hn : K*log (2/ε) ≤ (n:ℝ))
    (hm : (∫⁻ t, ENNReal.ofReal (exp (N t / K)) ∂μ) ≤ 2) :
    μ.real {t | n < N t} ≤ ε := by
  let S := {t | n < N t}
  let r := fun t => ENNReal.ofReal (exp (N t / K))
  have hr : Measurable r :=
    (measurable_of_countable (fun k : ℕ => ENNReal.ofReal (exp (k/K)))).comp hN
  have h : ENNReal.ofReal (2/ε) * μ S ≤ 2 := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono hr ?_).trans
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hm)
    intro t ht
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← log_le_iff_le_exp (by positivity)]
    exact (le_div_iff₀' hK).mpr (hn.trans (Nat.cast_le.mpr (Nat.le_of_lt ht)))
  have ha := ENNReal.toReal_mono (by norm_num) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofNat,
    div_mul_eq_mul_div,div_le_iff₀ hε] at ha
  exact le_of_mul_le_mul_left ha (by norm_num : (0:ℝ)<2)

theorem deterministic {C ε : ℝ} (hε : 0 < ε) (h : ε ≤ 1 / exp 1)
    (hA : ∀ d : ℕ, 0 < d → ∃ A : Algorithm (E d) (E d), ∀ f, Lip 1 f →
      ∃ (y : A.Ω → E d) (N : A.Ω → ℕ), Measurable y ∧ Measurable N ∧
        (∀ᵐ t ∂A.μ, A.EndsAt f t (y t) (N t)) ∧ Exact f (A.μ.map y) ∧
        (∫⁻ t, ENNReal.ofReal (exp (N t / exp (C*(1+(1:ℝ)^2)))) ∂A.μ) ≤ 2) :
    ∃ n : ℕ, FitsCap n ε 1 ∧ (n:ℝ) ≤ (2*exp (C*(1+(1:ℝ)^2))+1)*log (1/ε) := by
  let K := exp (C*(1+(1:ℝ)^2))
  let t := log (1/ε)
  have hK : 0 < K := exp_pos _
  have ht : 1 ≤ t := by
    apply (le_log_iff_exp_le (by positivity : 0 < 1/ε)).mpr
    exact (le_div_iff₀' hε).mpr ((le_div_iff₀ (exp_pos _)).mp h)
  have he : log (2/ε) ≤ 2*t := by
    rw [show (2:ℝ)/ε = 2 * (1/ε) by ring,log_mul (by norm_num) (by positivity)]
    change log 2 + t ≤ _
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let n := ⌈2*K*t⌉₊
  have hb : K*log (2/ε) ≤ (n:ℝ) :=
    (mul_le_mul_of_nonneg_left he hK.le).trans
      ((show K*(2*t) = 2*K*t by ring).trans_le (Nat.le_ceil _))
  refine ⟨n,?_,?_⟩
  · intro d hd
    obtain ⟨A,hA⟩ := hA d hd
    refine ⟨A.cut n 0,A.cut_capped n 0,?_⟩
    intro f hf
    obtain ⟨y,N,hy,hN,hr,hg,hm⟩ := hA f hf
    obtain ⟨y',N',hy',hN',hr',hg',_⟩ :=
      Algorithm.cut_exact hy hN hr hg (cut_tail hN hK hε hb hm) zero_le_one
    exact ⟨y',N',hy',hN',hr',hg',le_top⟩
  · change (n:ℝ) ≤ (2*K+1)*t
    have ht' := zero_le_one.trans ht
    exact (Nat.ceil_lt_add_one (show 0 ≤ 2*K*t by positivity)).le.trans (by linarith)

theorem order (h : ExponentialSampler) : SharpBudget := by
  obtain ⟨c,hc,δ,hδ,hl⟩ := Hard.cap_lower
  obtain ⟨C,_,h⟩ := h
  refine ⟨c,2*exp (C*(1+(1:ℝ)^2))+1,min δ (1/exp 1),hc,by positivity,by positivity,?_⟩
  intro ε hε he
  exact ⟨deterministic hε (le_min_iff.mp he).2 (h 1 zero_le_one),
    hl ε hε (le_min_iff.mp he).1⟩

end Tail

/-- Theorem 3. An exact sampler with exponentially bounded work and
the sharp deterministic cap order at unit Lipschitz constant. -/
theorem theorem3 : BudgetClaim := ⟨Tail.exponential,Tail.order Tail.exponential⟩

end GaussianTilts.Paper
