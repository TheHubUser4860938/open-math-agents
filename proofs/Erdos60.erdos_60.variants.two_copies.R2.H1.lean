import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R2

-- Step Erdos60.erdos_60.variants.two_copies.R2.H1: hypothesis H1 of reduction Erdos60.erdos_60.variants.two_copies.R2
-- Credit: @TheHubUser4860938
-- H1 := ∀ᶠ n : ℕ in atTop,     (∃ q : ℕ, q.isPowerOfTwo ∧ n = q ^ 2 + q + 1) →     ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],       G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →       {H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)}.ncard ≠ 1

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R2.H1 := by
  sorry

