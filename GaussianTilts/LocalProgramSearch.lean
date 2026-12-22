module

public import GaussianTilts.LocalProgramColumns

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Bounded adaptive search. The forward call tests up to the forced
level. The reverse call only tests through its proposed level. -/

variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]
  {oracle : Program A (X × Space d × β) ℝ} {draw : Program A (X × Space d × T) β}
  {f : A → ℝ} {ν : Measure β} {μ : Measure T} {l : X → Space d → β → ℝ}
  {δ ξ r B : ℝ}
namespace Compile
variable (oracle δ)

theorem branch_yes {Y : Type*} [MeasurableSpace Y] {p q : Program A X Y}
    {s : Set X} {hs : MeasurableSet s} {x : X} {y : Y} {n : ℕ}
    (hx : x ∈ s) (h : p.RunsLE f x y n) : (Program.branch s hs p q).RunsLE f x y n := by
  obtain ⟨k,hk,hp⟩ := h
  exact ⟨k,hk,hp.branch_true hs q hx⟩

theorem branch_no {Y : Type*} [MeasurableSpace Y] {p q : Program A X Y}
    {s : Set X} {hs : MeasurableSet s} {x : X} {y : Y} {n : ℕ}
    (hx : x ∉ s) (h : q.RunsLE f x y n) : (Program.branch s hs p q).RunsLE f x y n := by
  obtain ⟨k,hk,hq⟩ := h
  exact ⟨k,hk,hq.branch_false hs p hx⟩

abbrev SearchInput (X : Type*) (d : ℕ) (β : Type*) := X × Pair d × β × Tests d

def testInput (k : ℕ) (z : SearchInput X d β) : ArcInput X d β k :=
  (z.1,z.2.1,z.2.2.1,(testAt z.2.2.2 k).2)

theorem testInput_measurable (k : ℕ) :
    Measurable (testInput (X := X) (d := d) (β := β) k) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
    (((testAt_measurable d k).comp measurable_snd.snd.snd).snd)))

def keepGoing (k : ℕ) : Set (SearchInput X d β × ℝ) :=
  {z | k < lastLevel d ∧ threshold (testAt z.1.2.2.2 k).1 * amp k < z.2}

theorem keepGoing_measurable (k : ℕ) :
    MeasurableSet (keepGoing (X := X) (d := d) (β := β) k) := by
  have h : Measurable (fun z : SearchInput X d β × ℝ =>
      threshold (testAt z.1.2.2.2 k).1 * amp k) :=
    (threshold_measurable.comp (((testAt_measurable d k).comp
      measurable_fst.snd.snd.snd).fst)).mul_const _
  by_cases hk : k < lastLevel d
  · simpa only [keepGoing, hk, true_and] using measurableSet_lt h measurable_snd
  · simp [keepGoing,hk]

def search (n j : ℕ) : ℕ → ℕ → Program A (SearchInput X d β) ℕ
  | 0, k => Program.pure A (fun _ => k) measurable_const
  | a+1, k =>
    ((testValue oracle δ k (pathIndex n j k)).pre (testInput k) (testInput_measurable k)).bind
      (Program.branch (keepGoing k) (keepGoing_measurable k)
        ((search n j a (k+1)).pre Prod.fst measurable_fst)
        (Program.pure A (fun _ => k) measurable_const))

def searchCharge (stop cap a k : ℕ) := (min (stop+1) (k+a) - k) * (2*rows cap)

theorem charge_stop {stop cap a k : ℕ} (hk : k ≤ stop) (hc : k ≤ cap) :
    2*rows k + 0 ≤ searchCharge stop cap (a+1) k := by
  rw [searchCharge, add_zero]
  refine le_trans (Nat.mul_le_mul_left 2 (rows_mono hc)) ?_
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem charge_next {stop cap a k : ℕ} (hk : k < stop) (hc : k ≤ cap) :
    2*rows k + searchCharge stop cap a (k+1) ≤ searchCharge stop cap (a+1) k := by
  have h : min (stop+1) (k+(a+1)) - k =
      1 + (min (stop+1) (k+1+a) - (k+1)) := by omega
  rw [searchCharge,searchCharge,h,add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (rows_mono hc)) _

end Compile

open Compile
namespace Request
variable [Nonempty A] (D : Request oracle draw f ν μ l δ ξ r B)
include D

theorem runs_search (n j : ℕ) (x : X) (p : Pair d) (v : β) (t : Tests d)
    {s : ℕ} (hs : firstStop (l x) δ p n j v t = s) (a k cap : ℕ)
    (hk : k ≤ s) (hc : k+a ≤ cap+1 ∨ s ≤ cap) :
    (search oracle δ n j a k).RunsLE f (x,p,v,t)
      (min s (k+a)) (searchCharge s cap a k) := by
  have ht := (firstStop_eq _ _ _ _ _ _ _ _).mp hs
  induction a generalizing k with
  | zero =>
    rw [search, show min s (k+0) = k from min_eq_right hk]
    exact (Program.runs_pure A f (g := fun _ => k) measurable_const _).le.mono (Nat.zero_le _)
  | succ a ih =>
    have hc' : k ≤ cap := by omega
    let y := arcTest (l x) δ p k (pathIndex n j k) v (testAt t k).2.1 (testAt t k).2.2
    have hy : ((testValue oracle δ k (pathIndex n j k)).pre (testInput k)
        (testInput_measurable k)).RunsLE f (x,p,v,t) y (2*rows k) :=
      D.runs_testValue k (pathIndex n j k) x p v (testAt t k).2
    rw [search]
    rcases hk.eq_or_lt with h|h
    · subst k
      have hn : ((x,p,v,t),y) ∉ keepGoing s := ht.1
      rw [min_eq_left (by omega : s ≤ s+(a+1))]
      refine Program.RunsLE.mono (Program.RunsLE.bind hy (branch_no hn ?_))
        (charge_stop le_rfl hc')
      exact (Program.runs_pure A f (g := fun _ => s) measurable_const _).le
    · have hp : ((x,p,v,t),y) ∈ keepGoing k := ht.2 k h
      refine Program.RunsLE.mono (Program.RunsLE.bind hy (branch_yes hp ?_))
        (charge_next h hc')
      rw [show k+(a+1) = k+1+a by omega]
      exact ih (k+1) (by omega) (by omega)

theorem runs_find (j : ℕ) (x : X) (p : Pair d) (v : β) (t : Tests d)
    {s : ℕ} (hs : firstStop (l x) δ p (lastLevel d) j v t = s) :
    (search oracle δ (lastLevel d) j (lastLevel d) 0).RunsLE f (x,p,v,t)
      s ((s+1)*(2*rows s)) := by
  have h := D.runs_search (lastLevel d) j x p v t hs (lastLevel d) 0 s (Nat.zero_le _)
    (Or.inr le_rfl)
  have hl : s ≤ lastLevel d := hs ▸ firstStop_le _ _ _ _ _ _ _
  rw [zero_add,min_eq_left hl] at h
  exact h.mono (Nat.mul_le_mul_right _ (by omega))

theorem runs_check (i j : ℕ) (x : X) (p : Pair d) (v : β) (t : Tests d) :
    (search oracle δ i j (i+1) 0).RunsLE f (x,p,v,t)
      (min (firstStop (l x) δ p i j v t) (i+1)) ((i+1)*(2*rows i)) := by
  have h := D.runs_search i j x p v t rfl (i+1) 0 i (Nat.zero_le _) (Or.inl (by omega))
  rw [zero_add] at h
  exact h.mono (Nat.mul_le_mul_right _ (by omega))

end Request
end GaussianTilts.Local
