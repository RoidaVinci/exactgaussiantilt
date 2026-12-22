module
public import GaussianTilts.BalancedWrapper
public import GaussianTilts.BalancedFastRecord

@[expose] public section

/-! The potential route follows the fair child bits even past stopping.
This permits comparisons with arbitrary potential gate events. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

abbrev Route (d : ℕ) := Fin (intervals d) × Tape fast d
abbrev Forward (d : ℕ) := Fin 16 × Route d
abbrev Scene (d : ℕ) := Pool d × Forward d

abbrev routeLaw (d : ℕ) := (fair (Fin (intervals d))).prod (tapeLaw fast d)
abbrev forwardLaw (d : ℕ) := (fair (Fin 16)).prod (routeLaw d)
abbrev sceneLaw (d : ℕ) := (poolLaw d).prod (forwardLaw d)

variable {d : ℕ}

theorem forward_probability (hd : 0 < d) : IsProbabilityMeasure (forwardLaw d) := by
  let : NeZero (intervals d) := ⟨(intervals_pos hd).ne'⟩
  infer_instance

def path (r : Route d) : ℕ → ℕ × E d
  | 0 => (r.1,0)
  | i+1 => (child (path r i).1 (r.2 i).2.1, jitter fast i (path r i).2 (r.2 i).2.2)

def patch (r : Route d) (i : ℕ) (D : Draw d (halfCount fast i)) : Route d :=
  (r.1,Function.update r.2 i (D,(r.2 i).2))

theorem patch_path (r : Route d) (i : ℕ) (D : Draw d (halfCount fast i)) (k : ℕ) :
    path (patch r i D) k = path r k := by
  have he (j : ℕ) : ((patch r i D).2 j).2 = (r.2 j).2 := by
    by_cases h : j = i
    · subst j; simp [patch]
    · simp [patch,Function.update_of_ne h]
  induction k with
  | zero => rfl
  | succ k ih => rw [path,ih,he]; rfl

@[simp] theorem patch_here (r : Route d) (i : ℕ) (D : Draw d (halfCount fast i)) :
    ((patch r i D).2 i).1 = D := by simp [patch]

def pair (z : Pool d) (a : Fin 16) : Pair d := (z.1,z.2 a)
def track (x : Scene d) := pair x.1 x.2.1
def plane (x : Scene d) (i : ℕ) := path x.2.2 i
def current (x : Scene d) (i : ℕ) := (x.2.2.2 i).1

def limit (p : Pair d) : ℕ := ⌈radius p⌉₊
def length (x : Scene d) := limit (track x) + 2

theorem limit_covers (p : Pair d) : covers fast p (limit p) := by
  have h (k : ℕ) : (k:ℝ) + 1 ≤ 2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold covers s
  change radius p ≤ 3.4 * (3.6 * 2^(limit p))
  have hp : radius p ≤ limit p := Nat.le_ceil _
  linarith [h (limit p),show 0 ≤ (2:ℝ)^limit p by positivity]

variable (f : E d → ℝ) (x : Scene d)

def entries (i : ℕ) :=
  readings fast f (track x) i (plane x i).1 (plane x i).2 (current x i)

def value (i : ℕ) := payment fast i (current x i).1 (entries f x i)
def testStat (i : ℕ) := statistic (current x i).1 (entries f x i)
def trigger (i : ℕ) := passes fast (radius (track x)) i (testStat f x i)
def reach (i : ℕ) := ∀ j < i, trigger f x j

theorem reach_zero : reach f x 0 := by simp [reach]
theorem reach_step (i : ℕ) : reach f x (i+1) ↔ reach f x i ∧ trigger f x i := by
  simp only [reach, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨fun j hj => h j (by omega), h i le_rfl⟩,
    fun ⟨h,t⟩ j hj => (Nat.lt_or_eq_of_le hj).elim (h j) (fun e => e.symm ▸ t)⟩

theorem reach_finite (i : ℕ) (hr : reach f x i) : i < length x := by
  rw [length]
  by_contra! h
  have hpass := hr (limit (track x)+1) (by omega)
  simp only [trigger,passes] at hpass
  exact (limit_covers _).not_gt hpass.2

def threshold : ℕ → ℝ
  | 0 => 6.55
  | i+1 => 2.8 * s fast i

def gate (i : ℕ) := threshold i < testStat f x i

theorem reach_gate (i : ℕ) (hr : reach f x (i+1)) : gate f x i := by
  have h := ((reach_step f x i).mp hr).2
  cases i with
  | zero => exact h
  | succ i => exact h.1

def output := record fast f (track x) (limit (track x)) x.2.2.1 x.2.2.2

theorem output_floor : 4.65 ≤ output f x :=
  score_floor fast_basic f (track x) x.2.2.2 (limit (track x)+1) 0 x.2.2.1 0

open Classical in
def fee := ∑ i ∈ Finset.range (length x), if reach f x i then size fast i else 0

def amplitude : ℕ → Bool → ℝ
  | 0, false => 0.878
  | 0, true => 0.0154
  | i+1, _ => Arc.mass fast i

def tilt : ℕ → Bool → ℝ
  | 0, false => 2.9
  | 0, true => 6.9
  | _+1, false => 0
  | i+1, true => 1.15 * s fast i

def weightAt (i : ℕ) (b : Bool) :=
  likelihood (current x i).1 (tilt i b) (entries f x i)

theorem amplitude_pos (i : ℕ) (b : Bool) : 0 < amplitude i b := by
  cases i with
  | zero => cases b <;> norm_num [amplitude]
  | succ i => exact fast_basic.mass_pos i

theorem tilt_nonneg (i : ℕ) (b : Bool) : 0 ≤ tilt i b := by
  cases i with
  | zero => cases b <;> norm_num [tilt]
  | succ i =>
    cases b with
    | false => exact le_rfl
    | true => exact mul_nonneg (by norm_num) (fast_basic.s_pos i).le

theorem weightAt_pos (i : ℕ) (b : Bool) : 0 < weightAt f x i b := likelihood_pos _ _ _

theorem value_split (i : ℕ) :
    value f x i = (if i = 0 then 4.65 else 0) +
      (amplitude i false * weightAt f x i false + amplitude i true * weightAt f x i true) := by
  cases i with
  | zero =>
    simp only [value,payment,weightAt,amplitude,tilt,ite_true,fast]
    ring
  | succ i =>
    have hz : weightAt f x (i+1) false = 1 := by
      simp [weightAt,tilt,likelihood,normalizer]
    rw [hz]
    simp only [value,payment,weightAt,amplitude,tilt,ite_eq_right (Nat.succ_ne_zero i)]
    ring

end GaussianTilts.Paper.Balanced.Wrapper
