import Target

private theorem subset_addTiedVertices {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → ℕ) (S : Finset V) :
    S ⊆ UnitDetour.addTiedVertices D S :=
  Finset.subset_union_left

private theorem addTiedVertices_subset_of_isDDD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S T : Finset V} (hT : UnitDetour.IsDDD G T) (hST : S ⊆ T) :
    UnitDetour.addTiedVertices (UnitDetour.distance G) S ⊆ T := by
  intro w hw
  rcases Finset.mem_union.mp hw with hw | hw
  · exact hST hw
  · obtain ⟨u, hu, v, hv, huv, hTie⟩ := (Finset.mem_filter.mp hw).2
    by_contra hwT
    exact hT.2.2 w hwT u (hST hu) v (hST hv) huv hTie

private theorem seed_subset_expandPair {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → ℕ) (u v : V) (k : ℕ) :
    ({u, v} : Finset V) ⊆ UnitDetour.expandPair D u v k := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact ih.trans (subset_addTiedVertices D _)

private theorem expandPair_subset_of_isDDD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {T : Finset V} (hT : UnitDetour.IsDDD G T)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (k : ℕ) :
    UnitDetour.expandPair (UnitDetour.distance G) u v k ⊆ T := by
  induction k with
  | zero => simpa [UnitDetour.expandPair, Finset.insert_subset_iff] using And.intro hu hv
  | succ k ih => exact addTiedVertices_subset_of_isDDD hT ih

private theorem isDDD_of_fixed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hne : S.Nonempty) (hproper : S ≠ Finset.univ)
    (hfix : UnitDetour.addTiedVertices (UnitDetour.distance G) S = S) :
    UnitDetour.IsDDD G S := by
  refine ⟨hne, hproper, ?_⟩
  intro w hw u hu v hv huv hTie
  apply hw
  rw [← hfix]
  exact Finset.mem_union_right _ <| Finset.mem_filter.mpr
    ⟨Finset.mem_univ w, u, hu, v, hv, huv, hTie⟩

private theorem expandPair_card_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hsmall : ∀ S : Finset V, UnitDetour.IsDDD G S → S.card ≤ 1)
    {u v : V} (huv : u ≠ v) (k : ℕ) :
    min (Fintype.card V) (k + 2) ≤
      (UnitDetour.expandPair (UnitDetour.distance G) u v k).card := by
  induction k with
  | zero =>
    simp [UnitDetour.expandPair, Finset.card_pair huv]
  | succ k ih =>
    let S := UnitDetour.expandPair (UnitDetour.distance G) u v k
    let T := UnitDetour.addTiedVertices (UnitDetour.distance G) S
    have hST : S ⊆ T := subset_addTiedVertices _ _
    change min (Fintype.card V) (k + 1 + 2) ≤ T.card
    change min (Fintype.card V) (k + 2) ≤ S.card at ih
    by_cases hfull : S = Finset.univ
    · have hT : T = Finset.univ :=
        le_antisymm (Finset.subset_univ T) (hfull ▸ hST)
      simp [hT]
    · have hseed : ({u, v} : Finset V) ⊆ S := seed_subset_expandPair _ _ _ _
      have htwo : 2 ≤ S.card := by
        simpa [Finset.card_pair huv] using Finset.card_le_card hseed
      have hstrict : S.card < T.card := by
        refine Finset.card_lt_card (ssubset_of_subset_of_ne hST ?_)
        intro heq
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hle := hsmall S (isDDD_of_fixed hne hfull heq.symm)
        omega
      have hnotFull := S.card_lt_iff_ne_univ.mpr hfull
      omega

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G _ horder
  constructor
  · intro h u v huv
    have hsmall (S : Finset V) (hS : UnitDetour.IsDDD G S) : S.card ≤ 1 := by
      obtain ⟨T, hST, hT⟩ := Finite.exists_le_maximal hS
      exact (Finset.card_le_card hST).trans (h.2.2 ⟨T, hT, rfl⟩)
    let C := UnitDetour.expandPair (UnitDetour.distance G) u v (Fintype.card V)
    have hcard : Fintype.card V ≤ C.card := by
      simpa [C] using expandPair_card_lower_bound hsmall huv (Fintype.card V)
    exact C.eq_univ_of_card (le_antisymm C.card_le_univ hcard)
  · intro h
    have hsmall (S : Finset V) (hS : UnitDetour.IsDDD G S) : S.card ≤ 1 := by
      by_contra! hcard
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
      have hsub := expandPair_subset_of_isDDD hS hu hv (Fintype.card V)
      rw [h u v huv] at hsub
      exact hS.2.1 (le_antisymm (Finset.subset_univ S) hsub)
    have heq (k : ℕ) (hk : k ∈ UnitDetour.maximalOrders G) : k = 1 := by
      obtain ⟨S, hS, rfl⟩ := hk
      exact le_antisymm (hsmall S hS.1) (Finset.card_pos.mpr hS.1.1)
    obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega)
    have hs : UnitDetour.IsDDD G ({u} : Finset V) := by
      refine ⟨Finset.singleton_nonempty u, ?_, ?_⟩
      · intro hfull
        have hv' : v ∈ ({u} : Finset V) := hfull ▸ Finset.mem_univ v
        exact huv (Finset.mem_singleton.mp hv').symm
      · simp
    obtain ⟨T, _, hT⟩ := Finite.exists_le_maximal hs
    have hmem : T.card ∈ UnitDetour.maximalOrders G := ⟨T, hT, rfl⟩
    have hone : 1 ∈ UnitDetour.maximalOrders G := (heq T.card hmem) ▸ hmem
    exact ⟨⟨hone, fun k hk => (heq k hk).ge⟩, ⟨hone, fun k hk => (heq k hk).le⟩⟩
