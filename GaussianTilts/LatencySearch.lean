module

public import GaussianTilts.LatencyPair

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Search Routine Lip)
open Paper.Search (H base Record)
open Program (decode decode_law decode_measurable)

theorem account {d : ℕ} {Y : Record d} (hm : Measurable (Function.uncurry Y)) (z : E d × E d) :
    Search.q Y z = 1 - ∑' j, Search.p Y z j := by
  let D (j : ℕ) := {u | Y z u = (j,false)}
  have hu : Measurable (Y z) := hm.comp (measurable_const.prodMk measurable_id)
  have hv : MeasurableSet {u | (Y z u).2 = true} := hu.snd (measurableSet_singleton true)
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j h
    apply disjoint_left.mpr
    intro u ha hb
    exact h (congrArg Prod.fst ((show Y z u = (i,false) from ha).symm.trans hb))
  have he : {u | (Y z u).2 = true}ᶜ = ⋃ i, D i := by
    ext u
    simp only [mem_compl_iff,mem_ofPred_eq,mem_iUnion,D]
    rcases h : Y z u with ⟨i,b⟩
    cases b <;> simp
  have hx : Search.seed.real {u | (Y z u).2 = true}ᶜ = ∑' i, Search.p Y z i := by
    rw [measureReal_def,he,measure_iUnion hd (fun i => hu (measurableSet_singleton (i,false))),
      ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _]
    rfl
  rw [← hx,measureReal_compl hv,probReal_univ,Search.q]
  ring

abbrev Join (d : ℕ) := ((E d × E d) × ℝ)

def frontSeed (d : ℕ) (t : Join d) : Double d × Front (Double d) :=
  (WithLp.toLp 2 t.1,decode (frontLaw (Double d)) t.2)
def backSeed (d : ℕ) := decode (backLaw (Double d))
def release (d : ℕ) (p : Double d × Bool) := (p.1.ofLp,p.2)
theorem frontSeed_m (d : ℕ) : Measurable (frontSeed d) :=
  ((pair_transfer d).measurable.comp measurable_fst).prodMk
    ((decode_measurable _).comp measurable_snd)
theorem backSeed_m (d : ℕ) : Measurable (backSeed d) := decode_measurable _
theorem release_m (d : ℕ) : Measurable (release d) :=
  ((WithLp.prod_continuous_ofLp 2 _ _).measurable.comp measurable_fst).prodMk measurable_snd

def search (d : ℕ) (L B : ℝ) : Search d where
  full := Routine.ofProgram ((Code.full (max 1 L) (read d L)).pre (frontSeed d) (frontSeed_m d))
  test j := Routine.ofProgram
    ((Code.test (max 1 L) (read d L) j).pre (frontSeed d) (frontSeed_m d))
  reverse := Routine.ofProgram
    (((Code.reverse (max 1 L) B (read d L)).pre (backSeed d) (backSeed_m d)).post
      (release d) (release_m d))

variable {d : ℕ} {f : E d → ℝ} {L B : ℝ}

def Y (L : ℝ) (f : E d → ℝ) : Record d := fun z u =>
  record (max 1 L) (normalized L f) (WithLp.toLp 2 z) (decode (frontLaw (Double d)) u)
def R (L B : ℝ) (f : E d → ℝ) (u : ℝ) :=
  release d (Code.answer (max 1 L) B (normalized L f) (backSeed d u))
def work (d : ℕ) (u : ℝ) := (backSeed d u).1.charge

theorem Y_m (hL : 0 ≤ L) (hf : Lip L f) : Measurable (Function.uncurry (Y L f)) :=
  (record_m _ (normalize_lip hL hf).continuous.measurable).comp (frontSeed_m d)
theorem R_m (hL : 0 ≤ L) (hf : Lip L f) (B : ℝ) : Measurable (R L B f) :=
  (release_m d).comp ((Code.answer_m _ B (normalize_lip hL hf).continuous.measurable).comp
    (backSeed_m d))
theorem work_m (d : ℕ) : Measurable (work d) :=
  (measurable_of_countable Lot.charge).comp (backSeed_m d).fst

theorem spent (hL : 0 ≤ L) (hf : Lip L f) (hB : 100000000000000000 ≤ B)
    (u : ℝ) : (search d L B).reverse.RunsLE f u (R L B f u) (work d u) := by
  have h := Code.reverse_runs (le_max_left 1 L) hB (reads L f)
    (normalize_lip hL hf).continuous (backSeed d u)
  exact Routine.ofProgram_runsLE ((Program.RunsLE.pre (backSeed_m d) (w:=u) h).post (release_m d))

theorem search_front (hL : 0 ≤ L) (hf : Lip L f) (hB : 100000000000000000 ≤ B)
    {z : E d × E d} (hz : z ∈ Search.high L B f) (u : ℝ) :
    (search d L B).full.RunsLE f (z,u) (Y L f z u) (Search.budget 1100000000 f z (Y L f z u).1) := by
  let x := WithLp.toLp 2 z
  have hx := (high_eq L B f x).mpr hz
  have h := Code.full_runs (max 1 L) (reads L f) (normalize_lip hL hf).continuous
    (high_basic (le_max_left 1 L) hB hx 0).1 (decode (frontLaw _) u)
  refine Routine.ofProgram_runsLE (Program.RunsLE.pre (frontSeed_m d) (w:=(z,u)) (h.mono ?_))
  refine Lot.charge_bound _ |>.trans ?_
  unfold Search.budget Lot.len Y record label tag
  simp only [height_eq, x]
  exact le_rfl

theorem search_test (hL : 0 ≤ L) (hf : Lip L f) (hB : 100000000000000000 ≤ B)
    {z : E d × E d} (hz : z ∈ Search.high L B f) (u : ℝ) (j : ℕ) :
    ((search d L B).test j).RunsLE f (z,u) (decide (Y L f z u = (j,false)))
      (Search.budget 1100000000 f z j) := by
  let x := WithLp.toLp 2 z
  have hx := (high_eq L B f x).mpr hz
  have h := Code.test_runs (max 1 L) (reads L f) (normalize_lip hL hf).continuous
    (high_basic (le_max_left 1 L) hB hx 0).1 (decode (frontLaw _) u) j
  refine Routine.ofProgram_runsLE (Program.RunsLE.pre (frontSeed_m d) (w:=(z,u)) (h.mono ?_))
  refine Lot.charge_bound _ |>.trans ?_
  unfold Search.budget Lot.len tag
  simp only [height_eq,x]
  exact le_rfl

end GaussianTilts.Latency
