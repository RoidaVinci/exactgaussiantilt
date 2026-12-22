module

public import GaussianTilts.LatencyFine

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

def target (h : ℝ) (i : ℕ) := h/2*(1-width i)

theorem target_le {h : ℝ} (hh : 0 ≤ h) (i : ℕ) : target h i ≤ h/2 :=
  mul_le_of_le_one_right (by linarith) (sub_le_self _ (width_pos i).le)

theorem target_step (h : ℝ) (i : ℕ) :
    target h (i+1) - target h i = 16 * margin h i := by
  unfold target margin width
  rw [pow_succ]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : E → ℝ}

def probe (g : E → ℝ) (z G : E) (i : ℕ) := g (smooth (corr i) z G)
def crossed (g : E → ℝ) (z G : E) (j : ℕ) := target (g z) (j+1) ≤ probe g z G (j+1)

theorem probe_limit (hg : Continuous g) (z G : E) :
    Tendsto (probe g z G) atTop (𝓝 (g z)) := by
  have d : Tendsto decay atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have c : Tendsto corr atTop (𝓝 1) := by unfold corr; simpa using (tendsto_const_nhds (x:=1)).sub d
  have e : Tendsto (fun n => noise (corr n)) atTop (𝓝 0) := by
    simpa [noise] using ((tendsto_const_nhds (x:=1)).sub (c.pow 2)).sqrt
  apply (hg.tendsto z).comp
  simpa [smooth] using (c.smul_const z).add (e.smul_const G)

theorem crossing_exists (hg : Continuous g) (z G : E) (hz : 0 < g z) :
    ∃ j, crossed g z G j := by
  have h := (probe_limit hg z G).eventually
    (Ioi_mem_nhds (show g z / 2 < g z by linarith))
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  exact ⟨n, (target_le hz.le _).trans (le_of_lt (hn (n+1) (by omega)))⟩

theorem can_stop (g : E → ℝ) (p : E × E) :
    ∃ j, crossed g p.1 p.2 j ∨ ¬ ∃ i, crossed g p.1 p.2 i := by
  by_cases h : ∃ i, crossed g p.1 p.2 i
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  exact ⟨0,Or.inr h⟩

open scoped Classical in
def first (g : E → ℝ) (z G : E) := Nat.find (can_stop g (z,G))

theorem first_cross (hg : Continuous g) {z G : E} (hz : 0 < g z) :
    crossed g z G (first g z G) := by
  classical
  exact (Nat.find_spec (can_stop g (z,G))).resolve_right
    (not_not_intro (crossing_exists hg z G hz))

theorem first_min {z G : E} {j : ℕ} (hj : j < first g z G) :
    ¬ crossed g z G j := by
  classical
  exact fun h => Nat.find_min (can_stop g (z,G)) hj (Or.inl h)

theorem first_iff (hg : Continuous g) {z G : E} (hz : 0 < g z) (j : ℕ) :
    first g z G = j ↔ crossed g z G j ∧ ∀ i < j, ¬ crossed g z G i := by
  constructor
  · rintro rfl
    exact ⟨first_cross hg hz, fun _ hi => first_min hi⟩
  rintro ⟨h1,h2⟩
  exact le_antisymm (le_of_not_gt fun h => first_min h h1)
    (le_of_not_gt fun h => h2 _ h (first_cross hg hz))

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem first_m (hg : Measurable g) : Measurable (Function.uncurry (first g)) := by
  classical
  have ha (i : ℕ) : MeasurableSet {p : E × E | crossed g p.1 p.2 i} := by
    unfold crossed target probe smooth
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have h : MeasurableSet {p : E × E | ∃ i, crossed g p.1 p.2 i} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion ha
  exact measurable_find (can_stop g) fun j => (ha j).union h.compl

theorem bad_coarse (l : Lot) (hg : LipschitzWith 1 g) (hc : (∫ G, g G ∂stdGaussian E) = 0)
    {z : E} (hz : 0 < g z) (hbad : ¬ coarseGood l g z) :
    (stdGaussian E).real {G | first g z G = l.j} ≤ 4*exp (-exponent l (g z)) := by
  let D (i : ℕ) := {G | err l (g z) < |probe g z G i - mean g z (corr i)|}
  have sub : {G | first g z G = l.j} ⊆ D l.j ∪ D (l.j+1) := by
    intro G h
    by_contra hs
    rw [Set.mem_union, not_or] at hs
    simp only [D, Set.mem_ofPred_eq, not_lt] at hs
    have a := abs_le.mp hs.1
    have b := abs_le.mp hs.2
    change first g z G = l.j at h
    have hu := first_cross (G:=G) hg.continuous hz
    rw [h, crossed] at hu
    have hd : mean g z (corr l.j) ≤ target (g z) l.j + err l (g z) := by
      by_cases h0 : l.j = 0
      · have e : mean g z (corr 0) = 0 := by
          simpa [mean, corr, decay, smooth, noise] using hc
        rw [h0, e]
        simpa [target, width] using (err_pos l hz).le
      have h' : l.j-1 < first g z G := by omega
      have f := lt_of_not_ge (first_min h')
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)] at f
      linarith
    apply hbad
    unfold coarseGood
    linarith [target_step (g z) l.j, err_le l hz]
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  exact (add_le_add (smooth_concentration hg le_rfl z (err_pos l hz) (j:=l.j))
    (smooth_concentration hg (corr_step l.j).le z (err_pos l hz))).trans (le_of_eq (by unfold exponent; ring))

end GaussianTilts.Latency
