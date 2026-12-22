module
public import GaussianTilts.BalancedFiber

@[expose] public section

/-! The inverse Gaussian map for a chosen mark. First replace one pool anchor by the second rotated endpoint, then recover the original auxiliary columns. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

variable {n : ℕ}

abbrev anchorLaw (d : ℕ) := Measure.pi (fun _ : Fin 16 => stdGaussian (E d))
abbrev Seed (d n : ℕ) := Pool d × Columns d n × E d
abbrev seed (d n : ℕ) := (poolLaw d).prod ((stdGaussian (Columns d n)).prod (stdGaussian (E d)))

def place (a : Fin 16) (θ : ℝ) (z : Pool d) (w : E d) : Pool d :=
  let p := Local.rotate θ (z.1,w)
  (p.1, Function.update z.2 a p.2)

theorem place_meas (a : Fin 16) (θ : ℝ) :
    Measurable (Function.uncurry (place (d := d) a θ)) := by
  have hm : Measurable (fun p : Pool d × E d => Local.rotate θ (p.1.1,p.2)) :=
    (Local.rotate_cont θ).measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  exact hm.fst.prodMk (Allocation.measurable_update (j := 4) measurable_fst.snd hm.snd a)

theorem place_law (a : Fin 16) (θ : ℝ) :
    MeasurePreserving (Function.uncurry (place (d := d) a θ))
      ((poolLaw d).prod (stdGaussian (E d))) (poolLaw d) := by
  let g := stdGaussian (E d)
  let y := anchorLaw d
  have h : MeasurePreserving (fun p : Pair d × Anchors d =>
      (p.1.1,Function.update p.2 a p.1.2)) ((g.prod g).prod y) (poolLaw d) :=
    ((MeasurePreserving.id g).prod ((Allocation.replace_law (j := 4) g a).comp Fiber.reverse)).comp
      (measurePreserving_prodAssoc g g y)
  exact h.comp (((Local.rotation_law θ).prod (MeasurePreserving.id y)).comp
    (Fiber.exchange g y g))

@[simp] theorem place_pair (a : Fin 16) (θ : ℝ) (z : Pool d) (w : E d) :
    pair (place a θ z w) a = Local.rotate θ (z.1,w) := by simp [pair,place]

theorem place_pos (a : Fin 16) (θ : ℝ) (z : Pool d) (w : E d) :
    position (pair (place a θ z w) a) θ = z.1 := by
  rw [place_pair]
  exact congrArg Prod.fst (Local.rotate_inv θ (z.1,w))

theorem place_speed (a : Fin 16) (θ : ℝ) (z : Pool d) (w : E d) :
    speed (pair (place a θ z w) a) θ = w := by
  rw [place_pair]
  exact congrArg Prod.snd (Local.rotate_inv θ (z.1,w))

def rebuild (a : Fin 16) (θ : ℝ) (ε : Word n) (b : Seed d n) : Pool d × Columns d n :=
  (place a θ b.1 (velocity ε b.2.1), projected ε b.2.2 b.2.1)

theorem rebuild_law (hn : 0 < n) (a : Fin 16) (θ : ℝ) (ε : Word n) :
    MeasurePreserving (rebuild (d := d) a θ ε) (seed d n)
      ((poolLaw d).prod (stdGaussian (Columns d n))) := by
  let z := poolLaw d
  let v := stdGaussian (Columns d n)
  let g := stdGaussian (E d)
  have h := (MeasurePreserving.id z).prod
    (Local.modeSwap_law (E := E d) (weight_sq hn ε))
  exact ((place_law a θ).prod (MeasurePreserving.id v)).comp
    ((Fiber.exchange z v g).comp ((measurePreserving_prodAssoc z v g).symm.comp h))

theorem projected_twice (hn : 0 < n) (ε : Word n) (w : E d) (V : Columns d n) :
    projected ε (velocity ε V) (projected ε w V) = V :=
  congrArg Prod.fst (Local.modeSwap_inv (weight_sq hn ε) (V,w))

def precenter (r : Route d) (i : ℕ) (u : E d) :=
  cos (width d i) • u + (path r i).2

def raw (f : E d → ℝ) (r : Route d) (i : ℕ)
    (u : E d) (V : Columns d (halfCount fast i)) : E (size fast i) :=
  WithLp.toLp 2 (fun j => probe fast f i (precenter r i u) (V j))

def theta (r : Route d) (i : ℕ) := angle d i (path r i).1

def restored (t : Forward d) (i : ℕ) (ε : Word (halfCount fast i))
    (b : Seed d (halfCount fast i)) : Scene d :=
  let p := rebuild t.1 (theta t.2 i) ε b
  (p.1,t.1,patch t.2 i (ε,p.2))

@[simp] theorem restored_plane (t : Forward d) (i : ℕ) (ε : Word (halfCount fast i))
    (b : Seed d (halfCount fast i)) :
    plane (restored t i ε b) i = path t.2 i := patch_path _ _ _ _

theorem restored_entries (f : E d → ℝ) (t : Forward d) (i : ℕ) (ε : Word (halfCount fast i))
    (b : Seed d (halfCount fast i)) :
    entries f (restored t i ε b) i = raw f t.2 i b.1.1 b.2.1 := by
  rw [entries,restored_plane]
  simp only [current,track,restored,rebuild,patch_here,readings,center,tangent,theta,
    place_pos,place_speed,observations,projected_twice (halfCount_pos _ _)]
  rfl

theorem restored_weight (f : E d → ℝ) (t : Forward d) (i : ℕ) (b : Bool)
    (ε : Word (halfCount fast i)) (u : Seed d (halfCount fast i)) :
    weightAt f (restored t i ε u) i b = likelihood ε (tilt i b) (raw f t.2 i u.1.1 u.2.1) := by
  rw [weightAt,restored_entries]
  simp only [current,restored,patch_here]

end GaussianTilts.Paper.Balanced.Wrapper
