module

public import GaussianTilts.LatencyForward
public import GaussianTilts.ProgramRepeat

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Code

open Program (RunsLE)

abbrev Input (E : Type) := E × ℝ × E

variable {Q E : Type} [MeasurableSpace Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}
  {f : Q → ℝ} {P : Program Q E ℝ}

def Reads (P : Program Q E ℝ) (f : Q → ℝ) (g : E → ℝ) :=
  ∀ z, P.RunsLE f z (g z) 2

def ask (P : Program Q E ℝ) (j : ℕ) : Program Q (Input E) Bool :=
  (P.pre (fun x => smooth (corr (j+1)) x.1 x.2.2) (by unfold smooth; fun_prop)).map
    (fun p => if target p.1.2.1 (j+1) ≤ p.2 then true else false)
    (Measurable.ite (measurableSet_le (by unfold target; fun_prop) measurable_snd)
      measurable_const measurable_const)

def hit (g : E → ℝ) (z G : E) (j : ℕ) :=
  if target (g z) (j+1) ≤ probe g z G (j+1) then true else false

variable [Nonempty Q]

theorem ask_runs (H : Reads P f g) (z G : E) (j : ℕ) :
    (ask P j).RunsLE f (z,g z,G) (hit g z G j) 2 := by
  have u : (P.pre (fun x : Input E => smooth (corr (j+1)) x.1 x.2.2)
      (by unfold smooth; fun_prop)).RunsLE f (z,g z,G) (probe g z G (j+1)) 2 := H (smooth (corr (j+1)) z G)
  exact u.map (g:=fun p => if target p.1.2.1 (j+1) ≤ p.2 then true else false)
    (Measurable.ite (measurableSet_le (by unfold target; fun_prop) measurable_snd)
      measurable_const measurable_const)

def scan (P : Program Q E ℝ) (j : ℕ) : Program Q (Input E) (Unit ⊕ ℕ) :=
  (ask P j).post (fun b => if b then .inr j else .inl ()) (measurable_of_countable _)

def search (P : Program Q E ℝ) : Program Q (Input E) ℕ := Program.retry (scan P)

theorem search_runs (H : Reads P f g) (hg : Continuous g) {z : E} (hz : 0 < g z) (G : E) :
    (search P).RunsLE f (z,g z,G) (first g z G) (2*(first g z G+1)) := by
  have a (j : ℕ) : (scan P j).RunsLE f (z,g z,G)
      (if hit g z G j then Sum.inr j else .inl ()) 2 :=
    (ask_runs H z G j).post (g := fun b => if b then Sum.inr j else .inl ())
      (measurable_of_countable _)
  have h := Program.runsLE_retry (p:=scan P) (x:=(z,g z,G)) (y:=first g z G)
    (c:=fun _ => 2) (f:=f) (n:=first g z G)
  suffices w : (Program.retry (scan P)).RunsLE f (z,g z,G) (first g z G)
      (∑ _ ∈ Finset.range (first g z G + 1), (2:ℕ)) by
    simpa [search,Nat.mul_comm] using w
  apply h
  · intro j hj
    have u := first_min hj
    unfold crossed at u
    simpa [hit,u] using a j
  · have u := first_cross (G:=G) hg hz
    unfold crossed at u
    simpa [hit,u] using a (first g z G)

def checked (j : ℕ) (v : Fin (j+1) → Bool) :=
  if v (Fin.last j) = true ∧ ∀ i : Fin j, v i.castSucc = false then true else false

def event (g : E → ℝ) (z G : E) (j : ℕ) :=
  checked j (fun i => hit g z G i.val)

def inspect (P : Program Q E ℝ) (j : ℕ) : Program Q (Input E) Bool :=
  (Program.collect (fun i : Fin (j+1) => ask P i.val)).post (checked j)
    (measurable_of_countable _)

theorem inspect_runs (H : Reads P f g) (z G : E) (j : ℕ) :
    (inspect P j).RunsLE f (z,g z,G) (event g z G j) (2*(j+1)) := by
  have h := Program.runsLE_collect (p:=fun i : Fin (j+1) => ask P i.val)
    (w:=fun _ => 2) (y:=fun i => hit g z G i.val) (fun i => ask_runs H z G i.val)
  have hc : (∑ _ : Fin (j+1), (2:ℕ)) = 2*(j+1) := by simp [Nat.mul_comm]
  rw [hc] at h
  exact h.post (measurable_of_countable (checked j))

omit [Nonempty Q] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem event_iff (hg : Continuous g) {z : E} (hz : 0 < g z) (G : E) (j : ℕ) :
    event g z G j = true ↔ first g z G = j := by
  rw [first_iff hg hz, event, checked]
  simp only [Fin.val_last,Fin.val_castSucc, ite_eq_left_iff, Bool.false_eq_true,
    imp_false,not_not]
  constructor
  · intro h
    exact ⟨by simpa [hit,crossed] using h.1, fun i hi => by
      simpa [hit,crossed] using h.2 ⟨i,hi⟩⟩
  · intro h
    exact ⟨by simpa [hit,crossed] using h.1, fun i => by
      simpa [hit,crossed] using h.2 i.val i.isLt⟩

end GaussianTilts.Latency.Code
