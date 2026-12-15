import Target

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n r F part cover _disjoint
  let projections (i : Fin r) := F.image fun A => A ∩ part i
  let restrict (A : Finset (Fin n)) (i : Fin r) := A ∩ part i
  rw [← Fintype.card_piFinset projections]
  apply Finset.card_le_card_of_injOn restrict
  · intro A hA
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hA
  · intro A _ B _ eq
    ext x
    have hx : x ∈ Finset.univ.biUnion part := cover ▸ Finset.mem_univ x
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    have localEq : A ∩ part i = B ∩ part i := congrFun eq i
    have same := Finset.ext_iff.mp localEq x
    simpa [Finset.mem_inter, hi] using same
