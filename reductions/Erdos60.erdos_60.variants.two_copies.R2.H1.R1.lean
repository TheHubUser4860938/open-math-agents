import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R2

-- Reduction Erdos60.erdos_60.variants.two_copies.R2.H1.R1 of step Erdos60.erdos_60.variants.two_copies.R2.H1
-- Credit: @TheHubUser4860938

/-!
# The boundary case of the two-copies step, split at the non-edge

`OMA.R_Erdos60_erdos_60_variants_two_copies_R2.H1` says that for all large `n` of the form
`q^2 + q + 1` (`q` a power of two), every graph on `n` vertices with `ex n C₄ + 1` edges contains
more than one copy of `C₄`. Two edges over is elementary — delete an edge of a copy and the
remainder still beats the extremal number, so a second copy survives — so the whole step lives at
`e G = ex n C₄ + 1`.

This file splits that boundary case at the non-edge, in a form that never mentions `q`:

* `H1` (structure) — for all large `n`, in every `C₄`-extremal `C₄`-free graph, every non-edge
  lies on at least two paths of length three. At the polarity orders this is codegree arithmetic:
  the orthogonal polarity graph has codegree `q + 1` on edges and `1` off them, so a non-edge
  between two vertices of degree `q + 1` lies on `(q - 1) + (q + 1) = 2q` such paths.
* `H2` (bridge) — the length-three paths across a non-edge of `F ≤ G` inject into the copies of
  `C₄` of `G`. This is verbatim the sibling step `Erdos60.erdos_60.variants.two_copies.R1.H2`, so
  the two reductions share one bridge.

`main` is the boundary case from the two: with `e G = ex n C₄ + 1` and exactly one copy `S` in
`G`, delete an edge `xy` of `S`. The remainder is `C₄`-free — any copy in it is a copy of `G`, so
it is `S`, and `S` uses the deleted edge — and it has `ex n C₄` edges. `H1` puts two length-three
paths between `x` and `y` in it; `H2` sends them to two copies of `G`, against the uniqueness of
`S`.

Since neither hypothesis mentions the arithmetic of `n`, the same pair settles the sibling steps
`R2.H2` and `R2.H3` too.
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H1_R1

open SimpleGraph Filter Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem cycleGraph_four_edge_card : (cycleGraph 4).edgeFinset.card = 4 := by decide

theorem deleteEdges_le' (e : Sym2 (Fin n)) : G.deleteEdges ({e} : Finset (Sym2 (Fin n))) ≤ G :=
  deleteEdges_le _

/-- Removing one edge removes exactly one edge. -/
theorem card_deleteEdges (e : Sym2 (Fin n)) (he : e ∈ G.edgeFinset) :
    #(G.deleteEdges ({e} : Finset (Sym2 (Fin n)))).edgeFinset = G.edgeFinset.card - 1 := by
  classical
  have key : (G.deleteEdges ({e} : Finset (Sym2 (Fin n)))).edgeFinset =
      G.edgeFinset \ ({e} : Finset (Sym2 (Fin n))) := by
    simpa using (edgeFinset_deleteEdges (s := ({e} : Finset (Sym2 (Fin n)))))
  rw [key, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem he]

/-- A copy of `C₄` has an edge, and that edge belongs to the ambient graph. -/
theorem exists_edge_of_copy (S : G.Subgraph) (hS : Nonempty (S.coe ≃g cycleGraph 4)) :
    ∃ e : Sym2 (Fin n), e ∈ (S : G.Subgraph).edgeSet ∧ e ∈ G.edgeFinset := by
  classical
  obtain ⟨eS⟩ := hS
  have hS4 : S.coe.edgeFinset.card = 4 := by
    rw [eS.card_edgeFinset_eq, cycleGraph_four_edge_card]
  obtain ⟨x, hx⟩ : S.coe.edgeFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro key
    rw [key, Finset.card_empty] at hS4
    omega
  have hex : x ∈ (S : G.Subgraph).coe.edgeSet := by simpa using hx
  set e : Sym2 (Fin n) := Sym2.map (Subtype.val : ↑S.verts → Fin n) x with he
  have heS : e ∈ (S : G.Subgraph).edgeSet := by
    rw [← Subgraph.image_coe_edgeSet_coe (G' := S)]
    exact Set.mem_image_of_mem _ hex
  exact ⟨e, heS, by rw [mem_edgeFinset]; exact Subgraph.edgeSet_subset (G' := S) heS⟩

/-- A copy inside `G` minus one edge is a copy of `G` that avoids that edge. -/
theorem exists_lift (e : Sym2 (Fin n))
    (T : (G.deleteEdges ({e} : Finset (Sym2 (Fin n)))).Subgraph)
    (hT : Nonempty (cycleGraph 4 ≃g T.coe)) :
    ∃ T' : G.Subgraph, Nonempty (T'.coe ≃g cycleGraph 4) ∧
      T'.edgeSet ⊆ (G.deleteEdges ({e} : Finset (Sym2 (Fin n)))).edgeSet := by
  obtain ⟨eT⟩ := hT
  set T' : G.Subgraph :=
    { verts := T.verts,
      Adj := T.Adj,
      adj_sub := fun h => deleteEdges_le' (G := G) e (T.adj_sub h),
      edge_vert := T.edge_vert,
      symm := T.symm } with ht'
  refine ⟨T', ?_, Subgraph.edgeSet_subset (G' := T)⟩
  show Nonempty (T.coe ≃g cycleGraph 4)
  exact ⟨eT.symm⟩

/-- Mathlib counts copies with the isomorphism the other way round. -/
theorem copyCount_copies (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.copyCount (cycleGraph 4) = ({H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)} :
      Set G.Subgraph).ncard := by
  classical
  have key : ({H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)} : Set G.Subgraph) =
      {G' : G.Subgraph | Nonempty (cycleGraph 4 ≃g G'.coe)} := by
    ext H'
    constructor
    · rintro ⟨f⟩
      exact ⟨f.symm⟩
    · rintro ⟨f⟩
      exact ⟨f.symm⟩
  rw [key]
  -- Mathlib's `copyCount` counts a `Finset.filter`, and `.ncard` counts the same set through
  -- `encard.toNat`: the two agree because the two finsets have the same elements.
  simp [SimpleGraph.copyCount]
  rw [Set.ncard_eq_toFinset_card, Set.Finite.toFinset_eq_toFinset]
  exact congrArg Finset.card (by ext z; simp)

/-- The graph under an edge of the unique copy is `C₄`-free. -/
theorem free_deleteEdges (S : G.Subgraph)
    (hS : ({H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)} : Set G.Subgraph) = {S})
    (e : Sym2 (Fin n)) (he : e ∈ (S : G.Subgraph).edgeSet) :
    (cycleGraph 4).Free (G.deleteEdges ({e} : Finset (Sym2 (Fin n)))) := by
  rw [Free]
  intro hcopy
  obtain ⟨T, hT⟩ := (isContained_iff_exists_iso_subgraph).mp hcopy
  obtain ⟨T', hT', hT'sub⟩ := exists_lift G e T hT
  have hmem : T' ∈ ({H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)} : Set G.Subgraph) := hT'
  rw [hS] at hmem
  have hkey : T' = S := Set.eq_of_mem_singleton hmem
  rw [← hkey] at he
  have hno : e ∉ (G.deleteEdges ({e} : Finset (Sym2 (Fin n)))).edgeSet := by
    rw [edgeSet_deleteEdges]
    simp
  exact hno (hT'sub he)

/-! ### The two hypotheses -/

/-- **The structure lemma.** For all large `n`, in every `C₄`-extremal `C₄`-free graph on `n`
vertices, every non-edge lies on at least two paths of length three. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      (cycleGraph 4).Free F →
      F.edgeFinset.card = extremalNumber n (cycleGraph 4) →
      ∀ x y : Fin n, x ≠ y → ¬ F.Adj x y →
        2 ≤ (Finset.univ.filter fun p : Fin n × Fin n =>
          F.Adj x p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 y).card

/-- **The bridge.** A non-edge of `F ≤ G` that lies on `k` paths of length three in `F` lies in at
least `k` copies of `C₄` in `G`: a path plus its chord is a copy, and distinct paths have distinct
edge sets. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F G : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x y : Fin n),
    F ≤ G → ¬ F.Adj x y → G.Adj x y →
      (Finset.univ.filter fun p : Fin n × Fin n =>
        F.Adj x p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 y).card ≤ G.copyCount (cycleGraph 4)

/-! ### The reduction -/

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R2.H1 := by
  intro h1 h2
  filter_upwards [h1] with n hn
  intro _ G _ hG
  classical
  -- the one copy, and one of its edges
  by_contra hone
  obtain ⟨S, hS⟩ := Set.ncard_eq_one.mp hone
  have hSmem : S ∈ ({H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)} : Set G.Subgraph) := by
    rw [hS]
    exact Set.mem_singleton S
  obtain ⟨e, heS, heG⟩ := exists_edge_of_copy G S hSmem
  set F := G.deleteEdges ({e} : Finset (Sym2 (Fin n))) with hF
  -- the graph under that edge is extremal and `C₄`-free
  have hfree : (cycleGraph 4).Free F := by
    rw [hF]
    exact free_deleteEdges G S hS e heS
  have hcard : (G.deleteEdges ({e} : Finset (Sym2 (Fin n)))).edgeFinset.card =
      extremalNumber n (cycleGraph 4) := by
    rw [card_deleteEdges G e heG, hG]
    omega
  -- its deleted edge is a non-edge of it, joined in `G`
  obtain ⟨x, y⟩ := e
  have hxy : G.Adj x y := by
    rw [← SimpleGraph.mem_edgeSet, ← mem_edgeFinset]
    exact heG
  have hle : F ≤ G := deleteEdges_le _
  have hnxy : ¬ F.Adj x y := by
    intro kad
    rw [← SimpleGraph.mem_edgeSet] at kad
    have hno : Sym2.mk x y ∉ F.edgeSet := by
      rw [hF]
      simp [edgeSet_deleteEdges, ← mem_edgeFinset]
    exact hno kad
  -- two paths of length three across the non-edge, and each is a copy of `C₄` in `G`
  have hpaths : 2 ≤ (Finset.univ.filter fun p : Fin n × Fin n =>
      F.Adj x p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 y).card :=
    hn F hfree hcard x y (Adj.ne' (adj_symm G hxy)) hnxy
  have hcopies : (Finset.univ.filter fun p : Fin n × Fin n =>
      F.Adj x p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 y).card ≤ G.copyCount (cycleGraph 4) :=
    h2 n F G x y hle hnxy hxy
  -- and the copy count is the size of the pinned set of copies
  rw [copyCount_copies G, hS, Set.ncard_singleton] at hcopies
  omega

end OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H1_R1
