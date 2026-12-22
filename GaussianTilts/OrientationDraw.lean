module

public import GaussianTilts.OrientationWeights

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation.SignDP

/-! Forward pass. The suffix table is a single argument to the draw
routine. Each iteration reads the next row, consumes one independent
uniform seed, selects a sign and records the new prefix sum. -/

variable {l p m : ℕ}

abbrev Tape (l : ℕ) := Fin l → ℝ
abbrev uniforms (l : ℕ) := Measure.pi fun _ : Fin l => unitUniform

open Classical in
def choose (q t : ℝ) := if t ∈ Set.Ioc 0 q then true else false

theorem choose_measurable : Measurable (Function.uncurry choose) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))
    measurable_const measurable_const

theorem choose_true {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    unitUniform.real {t | choose q t = true} = q := by
  have he : {t | choose q t = true} = Set.Ioc 0 q := by
    ext t
    simp [choose]
  rw [he,measureReal_def, uniform_pass hq, ENNReal.toReal_ofReal hq.1]

theorem choose_false {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    unitUniform.real {t | choose q t = false} = 1-q := by
  have he : {t | choose q t = false} = (Set.Ioc 0 q)ᶜ := by
    ext t
    simp [choose]
  rw [he, measureReal_compl measurableSet_Ioc, probReal_univ, measureReal_def,
    uniform_pass hq, ENNReal.toReal_ofReal hq.1]

/-- A fair auxiliary uniform selects exactly the prescribed conditional law. -/
theorem choose_law (m : ℕ) (hp : Even p) (d : Coeff l) (u x : ℝ) (b : Bool) :
    unitUniform.real {t | choose (chance m (table p d 0) u x true) t = b} =
      chance m (table p d 0) u x b := by
  have h := Set.Ioo_subset_Icc_self (chance_mem m hp d u x true)
  cases b
  · rw [choose_false h]
    linarith [chance_sum m hp d u x]
  · exact choose_true h

/-- Draw with a given precomputed table. The second component is the final
prefix sum. A true bit corresponds to the swap, i.e. sign −1. -/
def run (m : ℕ) : {l : ℕ} → Coeff l → Table p l → ℝ → Tape l → Signs l × ℝ
  | 0, _, _, u, _ => (Fin.elim0,u)
  | _+1, d, T, u, t =>
    let S := Fin.tail T
    let b := choose (chance m (S 0) u (d 0) true) (t 0)
    let z := run m (Fin.tail d) S (u + sign b * d 0) (Fin.tail t)
    (Fin.cons b z.1,z.2)

def sample (m p : ℕ) (d : Coeff l) (u : ℝ) (t : Tape l) :=
  run m d (table p d) u t

theorem run_prefix (m : ℕ) (d : Coeff l) (T : Table p l) (u : ℝ) (t : Tape l) :
    (run m d T u t).2 = u + signSum d (run m d T u t).1 := by
  induction l generalizing u with
  | zero => simp [run,signSum]
  | succ l ih =>
    rw [run]
    dsimp only
    rw [ih,signs_cons,add_assoc]

theorem sample_prefix (m p : ℕ) (d : Coeff l) (u : ℝ) (t : Tape l) :
    (sample m p d u t).2 = u + signSum d (sample m p d u t).1 := run_prefix _ _ _ _ _

def nextSign (m p : ℕ) (d : Coeff (l+1)) (u t : ℝ) :=
  choose (chance m (table p (Fin.tail d) 0) u (d 0) true) t

theorem sample_signs (m p : ℕ) (d : Coeff (l+1)) (u : ℝ) (t : Tape (l+1)) :
    (sample m p d u t).1 = Fin.cons (nextSign m p d u (t 0))
      (sample m p (Fin.tail d) (u + sign (nextSign m p d u (t 0)) * d 0) (Fin.tail t)).1 := by
  rw [sample,run]
  dsimp only
  rw [table_tail]
  rfl

/-- For a specified output vector the head event is a one-seed test and
the tail is a fresh run from the updated prefix. -/
theorem sample_eq_iff (m p : ℕ) (d : Coeff (l+1)) (u : ℝ) (t : Tape (l+1))
    (σ : Signs (l+1)) :
    (sample m p d u t).1 = σ ↔
    nextSign m p d u (t 0) = σ 0 ∧
      (sample m p (Fin.tail d) (u+sign (σ 0)*d 0) (Fin.tail t)).1 = Fin.tail σ := by
  rw [sample_signs]
  by_cases h : nextSign m p d u (t 0) = σ 0
  · rw [h]
    conv_lhs => rhs; rw [← Fin.cons_self_tail σ]
    rw [Fin.cons_inj]
  · have hn : ∀ v : Signs l, Fin.cons (nextSign m p d u (t 0)) v ≠ σ := by
      intro v hv
      exact h (by simpa using congrFun hv 0)
    exact iff_of_false (hn _) (fun hh => h hh.1)

end GaussianTilts.Allocation.SignDP
