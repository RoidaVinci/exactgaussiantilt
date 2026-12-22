module

public import GaussianTilts.ProgramChoice

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

namespace Program
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
  {x : X} {f : A → ℝ}

/-- A fixed finite succession of updates. The update may depend on previous
reports, ordinary input and the iteration number. -/
def loop (init : Program A X Y) (step : ℕ → Program A (X × Y) Y) : ℕ → Program A X Y
  | 0 => init
  | n+1 => (loop init step n).bind (step n)

theorem runs_loop {init : Program A X Y} {step : ℕ → Program A (X × Y) Y}
    {a : ℕ} {y : ℕ → Y} {w : ℕ → ℕ} (n : ℕ) (hi : init.Runs f x (y 0) a)
    (hs : ∀ i < n, (step i).Runs f (x,y i) (y (i+1)) (w i)) :
    (loop init step n).Runs f x (y n) (a + ∑ i ∈ Finset.range n, w i) := by
  induction n with
  | zero => simpa [loop]
  | succ n ih =>
    rw [loop, Finset.sum_range_succ,← add_assoc]
    exact (ih (fun i h => hs i (by omega))).bind (hs n (by omega))

/-- The number of updates can itself be a measurable input. It may be a
previously computed report, since this operation composes with bind. -/
def loopN (init : Program A X Y) (step : ℕ → Program A (X × Y) Y)
    (length : X → ℕ) (hl : Measurable length) :=
  select length hl (loop init step)

theorem runs_loopN {init : Program A X Y} {step : ℕ → Program A (X × Y) Y}
    {length : X → ℕ} (hl : Measurable length)
    {a : ℕ} {y : ℕ → Y} {w : ℕ → ℕ} (hi : init.Runs f x (y 0) a)
    (hs : ∀ i < length x, (step i).Runs f (x,y i) (y (i+1)) (w i)) :
    (loopN init step length hl).Runs f x (y (length x))
      (a + ∑ i ∈ Finset.range (length x), w i) :=
  runs_select hl _ (runs_loop _ hi hs)

theorem measurable_fin_cons (n : ℕ) :
    Measurable fun t : Y × (Fin n → Y) => (Fin.cons t.1 t.2 : Fin (n+1) → Y) := by
  refine Measurable.of_eval fun i => ?_
  cases i using Fin.cases with
  | zero => simpa using (measurable_fst (α := Y) (β := Fin n → Y))
  | succ i => simpa [Function.comp_def] using ((measurable_pi_apply i).comp
      (measurable_snd (α := Y) (β := Fin n → Y)))

/-- Run a finite array of programs in sequence. -/
def collectFin : (n : ℕ) → (Fin n → Program A X Y) → Program A X (Fin n → Y)
  | 0, _ => pure A (fun _ i => Fin.elim0 i) measurable_const
  | n+1, p => ((p 0).pair (collectFin n fun i => p i.succ)).post
      (fun t => Fin.cons t.1 t.2) (measurable_fin_cons n)

theorem runs_collectFin [Nonempty A] {n : ℕ} {p : Fin n → Program A X Y}
    {y : Fin n → Y} {w : Fin n → ℕ}
    (hp : ∀ i, (p i).Runs f x (y i) (w i)) :
    (collectFin n p).Runs f x y (∑ i, w i) := by
  induction n with
  | zero =>
    have he : y = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    rw [he,collectFin,Fintype.sum_empty]
    exact runs_pure A f measurable_const x
  | succ n ih =>
    have ht := ih (p := fun i => p i.succ) (y := fun i => y i.succ)
      (w := fun i => w i.succ) (fun i => hp i.succ)
    have he : (Fin.cons (y 0) (fun i : Fin n => y i.succ) : Fin (n+1) → Y) = y := by
      funext i
      cases i using Fin.cases <;> simp
    rw [collectFin, Fin.sum_univ_succ]
    convert ((hp 0).pair ht).post (measurable_fin_cons n) using 1
    exact he.symm

variable {ι : Type*} [Fintype ι]

def collect (p : ι → Program A X Y) : Program A X (ι → Y) :=
  let e := Fintype.equivFin ι
  (collectFin _ (fun i => p (e.symm i))).post
    (fun y i => y (e i)) (Measurable.of_eval fun i => measurable_pi_apply (e i))

theorem runs_collect [Nonempty A] {p : ι → Program A X Y} {y : ι → Y} {w : ι → ℕ}
    (hp : ∀ i, (p i).Runs f x (y i) (w i)) :
    (collect p).Runs f x y (∑ i, w i) := by
  let e := Fintype.equivFin ι
  have h := runs_collectFin (p := fun i => p (e.symm i)) (y := y ∘ e.symm)
    (w := w ∘ e.symm) (fun i => hp (e.symm i))
  have hm : Measurable (fun t : Fin (Fintype.card ι) → Y => fun i => t (e i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  have he : (fun i => (y ∘ e.symm) (e i)) = y := funext fun i => by simp
  have hs : (∑ i, (w ∘ e.symm) i) = ∑ i, w i := e.symm.sum_comp w
  have hh := h.post hm
  rw [he,hs] at hh
  exact hh

end Program

end GaussianTilts
