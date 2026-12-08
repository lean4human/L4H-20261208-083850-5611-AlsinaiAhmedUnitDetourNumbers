import Mathlib

/-- Edge lengths of simple paths with the given endpoints. -/
def UnitDetour.pathLengths {V : Type*} (G : SimpleGraph V) (x y : V) : Set ℕ :=
  {k | ∃ p : G.Walk x y, p.IsPath ∧ p.length = k}

/-- The greatest simple-path length on a finite connected graph. -/
noncomputable def UnitDetour.distance {V : Type*} (G : SimpleGraph V) (x y : V) : ℕ :=
  sSup (UnitDetour.pathLengths G x y)

/-- Every outside vertex distinguishes all distinct vertices in a nonempty proper set. -/
def UnitDetour.IsDDD {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      UnitDetour.distance G w u ≠ UnitDetour.distance G w v

/-- The lower and upper numbers are the least and greatest of these orders. -/
def UnitDetour.maximalOrders {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℕ :=
  {k | ∃ S : Finset V, Maximal (UnitDetour.IsDDD G) S ∧ S.card = k}

/-- Retain the current vertices and add every vertex that ties a pair in the set.
The matrix argument allows this step to be computed from a table of distances. -/
def UnitDetour.addTiedVertices {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → ℕ) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter (fun w =>
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ D w u = D w v)

/-- Start with the two selected vertices and take the specified number of rounds. -/
def UnitDetour.expandPair {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → ℕ) (u v : V) : ℕ → Finset V
  | 0 => {u, v}
  | k + 1 => UnitDetour.addTiedVertices D (UnitDetour.expandPair D u v k)

/-- Problem 4.4, first clause, with an explicit finite test for membership in the class. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → 2 ≤ Fintype.card V →
    ((IsLeast (UnitDetour.maximalOrders G) 1 ∧ IsGreatest (UnitDetour.maximalOrders G) 1) ↔
      ∀ u v : V, u ≠ v →
        UnitDetour.expandPair (UnitDetour.distance G) u v (Fintype.card V) = Finset.univ)
