module

public import GaussianTilts.ProgramSeed

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

namespace Program
variable {A B X W Y Z : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

/-- A pathwise upper bound, useful when a branch is charged conservatively. -/
def RunsLE (p : Program A X Y) (f : A → ℝ) (x : X) (y : Y) (n : ℕ) : Prop :=
  ∃ m ≤ n, p.Runs f x y m

variable {p : Program A X Y} {f : A → ℝ} {x : X} {y : Y} {z : Z} {m n : ℕ}

theorem Runs.le (hp : p.Runs f x y n) : p.RunsLE f x y n := ⟨n,le_rfl,hp⟩

theorem RunsLE.mono (hp : p.RunsLE f x y n) (h : n ≤ m) : p.RunsLE f x y m := by
  obtain ⟨k,hk,hp⟩ := hp
  exact ⟨k,hk.trans h,hp⟩

theorem RunsLE.unique (hp : p.RunsLE f x y n) {y' : Y} (hq : p.RunsLE f x y' m) :
    y = y' := by
  obtain ⟨_,_,hp⟩ := hp
  obtain ⟨_,_,hq⟩ := hq
  exact (hp.unique hq).2

theorem RunsLE.pre {g : W → X} (hg : Measurable g) {w : W}
    (h : p.RunsLE f (g w) y n) : (p.pre g hg).RunsLE f w y n := h

theorem RunsLE.post (h : p.RunsLE f x y n) {g : Y → Z} (hg : Measurable g) :
    (p.post g hg).RunsLE f x (g y) n := by
  obtain ⟨k,hk,hp⟩ := h
  exact ⟨k,hk,hp.post hg⟩

theorem RunsLE.map [Nonempty A] (hp : p.RunsLE f x y n)
    {g : X × Y → Z} (hg : Measurable g) :
    (p.map g hg).RunsLE f x (g (x,y)) n := by
  obtain ⟨k,hk,hp⟩ := hp
  exact ⟨k,hk,hp.map hg⟩

theorem RunsLE.bind {q : Program A (X × Y) Z}
    (hp : p.RunsLE f x y n) (hq : q.RunsLE f (x,y) z m) :
    (p.bind q).RunsLE f x z (n+m) := by
  obtain ⟨k,hk,hp⟩ := hp
  obtain ⟨j,hj,hq⟩ := hq
  exact ⟨k+j,Nat.add_le_add hk hj,hp.bind hq⟩

theorem RunsLE.pair [Nonempty A] {q : Program A X Z} (hp : p.RunsLE f x y n)
    (hq : q.RunsLE f x z m) : (p.pair q).RunsLE f x (y,z) (n+m) := by
  obtain ⟨k,hk,hp⟩ := hp
  obtain ⟨j,hj,hq⟩ := hq
  exact ⟨k+j,Nat.add_le_add hk hj,hp.pair hq⟩

theorem RunsLE.translate {a : X × A → B} {b : (X × A) × ℝ → ℝ}
    {f : B → ℝ} {g : A → ℝ}
    (hp : p.RunsLE g x y n) (ha : Measurable a) (hb : Measurable b)
    (hg : ∀ u, g u = b ((x,u),f (a (x,u)))) :
    (p.translate a b ha hb).RunsLE f x y n := by
  obtain ⟨k,hk,hp⟩ := hp
  exact ⟨k,hk,hp.translate ha hb hg⟩

theorem runsLE_collect [Nonempty A] {ι : Type*} [Fintype ι]
    {p : ι → Program A X Y} {y : ι → Y} {w : ι → ℕ}
    (hp : ∀ i, (p i).RunsLE f x (y i) (w i)) :
    (collect p).RunsLE f x y (∑ i, w i) := by
  unfold RunsLE at hp
  choose k hk hp using hp
  exact ⟨∑ i, k i, Finset.sum_le_sum fun i _ => hk i, runs_collect hp⟩

theorem runsLE_loop {init : Program A X Y} {step : ℕ → Program A (X × Y) Y}
    {a : ℕ} {y : ℕ → Y} {w : ℕ → ℕ} (n : ℕ) (hi : init.RunsLE f x (y 0) a)
    (hs : ∀ i < n, (step i).RunsLE f (x,y i) (y (i+1)) (w i)) :
    (loop init step n).RunsLE f x (y n) (a + ∑ i ∈ Finset.range n, w i) := by
  induction n with
  | zero => simpa [loop]
  | succ n ih =>
    rw [loop, Finset.sum_range_succ,← add_assoc]
    exact (ih (fun i h => hs i (by omega))).bind (hs n (by omega))

end Program

end GaussianTilts
