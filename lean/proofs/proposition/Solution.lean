import Target

-- Vertices 0, 1, 2 form the triangle in the complement.
-- Vertices 3, 4, 5, 6 form the four-cycle in the complement.
private def medianGraph : SimpleGraph (Fin 7) where
  Adj x y := x ≠ y ∧ ¬ (x.val < 3 ∧ y.val < 3 ∨
    (3 ≤ x.val ∧ 3 ≤ y.val ∧ x.val % 2 ≠ y.val % 2))
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rintro (⟨hy, hx⟩ | ⟨hy, hx, hparity⟩)
    · exact h.2 (Or.inl ⟨hx, hy⟩)
    · exact h.2 (Or.inr ⟨hx, hy, hparity.symm⟩)⟩
  loopless := ⟨fun x h => h.1 rfl⟩

private instance : DecidableRel medianGraph.Adj := fun x y => by
  change Decidable (x ≠ y ∧ ¬ (x.val < 3 ∧ y.val < 3 ∨
    (3 ≤ x.val ∧ 3 ≤ y.val ∧ x.val % 2 ≠ y.val % 2)))
  infer_instance

private theorem medianGraph_two_step (x y : Fin 7) :
    x = y ∨ medianGraph.Adj x y ∨ ∃ z, medianGraph.Adj x z ∧ medianGraph.Adj z y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem medianGraph_connected : medianGraph.Connected := by
  refine SimpleGraph.Connected.mk ?_
  intro x y
  rcases medianGraph_two_step x y with rfl | h | ⟨z, hxz, hzy⟩
  · exact ⟨.nil⟩
  · exact ⟨.cons h .nil⟩
  · exact ⟨.cons hxz (.cons hzy .nil)⟩

private theorem medianGraph_dist (x y : Fin 7) :
    medianGraph.dist x y = if x = y then 0 else if medianGraph.Adj x y then 1 else 2 := by
  by_cases heq : x = y
  · subst y
    simp
  · by_cases hadj : medianGraph.Adj x y
    · simp [heq, hadj]
    · obtain ⟨z, hxz, hzy⟩ := (medianGraph_two_step x y).resolve_left heq |>.resolve_left hadj
      have hle := SimpleGraph.dist_le (.cons hxz (.cons hzy .nil))
      have hgt := medianGraph_connected.one_lt_dist_of_ne_of_not_adj heq hadj
      simpa [heq, hadj] using (show medianGraph.dist x y = 2 by
        simp at hle
        omega)

private theorem medianGraph_sum (x : Fin 7) :
    (∑ y : Fin 7, medianGraph.dist x y) = 8 := by
  simp only [medianGraph_dist]
  fin_cases x <;> decide

private def hasAdjacentNonneighbors (x : Fin 7) : Prop :=
  ∃ a b : Fin 7, a ≠ x ∧ b ≠ x ∧ ¬ medianGraph.Adj x a ∧
    ¬ medianGraph.Adj x b ∧ medianGraph.Adj a b

private theorem medianGraph_separates (σ : SimpleGraph.Iso medianGraph medianGraph)
    (hσ : σ 0 = 3) : False := by
  have hzero : ¬ hasAdjacentNonneighbors 0 := by
    unfold hasAdjacentNonneighbors
    decide
  have hthree : hasAdjacentNonneighbors 3 := by
    unfold hasAdjacentNonneighbors
    decide
  obtain ⟨a, b, ha, hb, hna, hnb, hab⟩ := hthree
  apply hzero
  have hi : σ.symm 3 = 0 := by rw [← hσ]; exact σ.symm_apply_apply _
  refine ⟨σ.symm a, σ.symm b, ?_, ?_, ?_, ?_, σ.symm.map_adj_iff.mpr hab⟩
  · rw [← hi]
    exact fun h => ha (σ.symm.injective h)
  · rw [← hi]
    exact fun h => hb (σ.symm.injective h)
  · rw [← hi, σ.symm.map_adj_iff]
    exact hna
  · rw [← hi, σ.symm.map_adj_iff]
    exact hnb

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨σ, hσ⟩ := h 7 medianGraph medianGraph_connected
    (fun x y => by rw [medianGraph_sum, medianGraph_sum]) 0 3
  exact medianGraph_separates σ hσ
