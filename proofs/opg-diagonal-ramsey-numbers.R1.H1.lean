import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

private lemma finite_ramsey_aux : ∀ s r b : ℕ, r + b = s →
    ∃ N : ℕ, ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin r)).IsContained C ∨ (⊤ : SimpleGraph (Fin b)).IsContained Cᶜ := by
  intro s
  classical
  induction s with
  | zero =>
    intro r b hsum
    have hr : r = 0 := by omega
    subst hr
    refine ⟨0, fun C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
  | succ s ih =>
    intro r b hsum
    rcases r with _ | r
    · refine ⟨0, fun C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
    · rcases b with _ | b
      · refine ⟨0, fun C => Or.inr ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
      · obtain ⟨N1, hN1⟩ := ih r (b + 1) (by omega)
        obtain ⟨N2, hN2⟩ := ih (r + 1) b (by omega)
        refine ⟨N1 + N2 + 1, fun C => ?_⟩
        let v0 : Fin (N1 + N2 + 1) := 0
        let S1 : Finset (Fin (N1 + N2 + 1)) := Finset.univ.filter fun u => u ≠ v0 ∧ C.Adj v0 u
        let S2 : Finset (Fin (N1 + N2 + 1)) := Finset.univ.filter fun u => u ≠ v0 ∧ ¬ C.Adj v0 u
        have hpart : S1.card + S2.card = N1 + N2 := by
          have hdisj : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            exact (Finset.mem_filter.mp hu2).2.2 (Finset.mem_filter.mp hu1).2.2
          have hunion : S1 ∪ S2 = Finset.univ.erase v0 := by
            ext u
            simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              Finset.mem_erase, true_and]
            tauto
          rw [← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_fin]
          omega
        by_cases h1 : N1 ≤ S1.card
        · obtain ⟨T1, hT1_sub, hT1_card⟩ := Finset.exists_subset_card_eq h1
          let e1 : Fin N1 ≃ T1 := (Fintype.equivFinOfCardEq (by simp [hT1_card])).symm
          let C1 : SimpleGraph (Fin N1) := SimpleGraph.comap (fun i => (e1 i : Fin (N1 + N2 + 1))) C
          rcases hN1 C1 with h | h
          · obtain ⟨f1⟩ := (h : Nonempty _)
            refine Or.inl ⟨⟨⟨fun i => Fin.cases v0 (fun j => (e1 (f1.toHom j) : Fin (N1 + N2 + 1))) i, ?_⟩, ?_⟩⟩
            · intro i1 i2 hij
              induction i1 using Fin.cases with
              | zero =>
                induction i2 using Fin.cases with
                | zero => exact False.elim (hij rfl)
                | succ j2 =>
                  have hmem : (e1 (f1.toHom j2) : Fin (N1 + N2 + 1)) ∈ S1 := hT1_sub (e1 (f1.toHom j2)).2
                  exact (Finset.mem_filter.mp hmem).2.2
              | succ j1 =>
                induction i2 using Fin.cases with
                | zero =>
                  have hmem : (e1 (f1.toHom j1) : Fin (N1 + N2 + 1)) ∈ S1 := hT1_sub (e1 (f1.toHom j1)).2
                  exact (Finset.mem_filter.mp hmem).2.2.symm
                | succ j2 =>
                  have hj : j1 ≠ j2 := fun heq => hij (congrArg Fin.succ heq)
                  exact f1.toHom.map_rel (by simpa using hj)
            · intro i1 i2 hi
              induction i1 using Fin.cases with
              | zero =>
                induction i2 using Fin.cases with
                | zero => rfl
                | succ j2 =>
                  exfalso
                  have hmem : (e1 (f1.toHom j2) : Fin (N1 + N2 + 1)) ∈ S1 := hT1_sub (e1 (f1.toHom j2)).2
                  exact (Finset.mem_filter.mp hmem).2.1 hi.symm
              | succ j1 =>
                induction i2 using Fin.cases with
                | zero =>
                  exfalso
                  have hmem : (e1 (f1.toHom j1) : Fin (N1 + N2 + 1)) ∈ S1 := hT1_sub (e1 (f1.toHom j1)).2
                  exact (Finset.mem_filter.mp hmem).2.1 hi
                | succ j2 =>
                  exact congrArg Fin.succ (f1.injective' (e1.injective (Subtype.ext hi)))
          · obtain ⟨g1⟩ := (h : Nonempty _)
            refine Or.inr ⟨⟨⟨fun j => (e1 (g1.toHom j) : Fin (N1 + N2 + 1)), ?_⟩, ?_⟩⟩
            · intro j1 j2 hj
              have hadj := g1.toHom.map_rel hj
              have hinj : (e1 (g1.toHom j1) : Fin (N1 + N2 + 1)) ≠ (e1 (g1.toHom j2) : Fin (N1 + N2 + 1)) := by
                intro heq
                exact (by simpa using hj : j1 ≠ j2) (g1.injective' (e1.injective (Subtype.ext heq)))
              exact ⟨hinj, hadj.2⟩
            · intro j1 j2 hj
              exact g1.injective' (e1.injective (Subtype.ext hj))
        · have h2 : N2 ≤ S2.card := by omega
          obtain ⟨T2, hT2_sub, hT2_card⟩ := Finset.exists_subset_card_eq h2
          let e2 : Fin N2 ≃ T2 := (Fintype.equivFinOfCardEq (by simp [hT2_card])).symm
          let C2 : SimpleGraph (Fin N2) := SimpleGraph.comap (fun i => (e2 i : Fin (N1 + N2 + 1))) C
          rcases hN2 C2 with h | h
          · obtain ⟨f2⟩ := (h : Nonempty _)
            refine Or.inl ⟨⟨⟨fun j => (e2 (f2.toHom j) : Fin (N1 + N2 + 1)), ?_⟩, ?_⟩⟩
            · intro j1 j2 hj
              exact f2.toHom.map_rel hj
            · intro j1 j2 hj
              exact f2.injective' (e2.injective (Subtype.ext hj))
          · obtain ⟨g2⟩ := (h : Nonempty _)
            refine Or.inr ⟨⟨⟨fun i => Fin.cases v0 (fun j => (e2 (g2.toHom j) : Fin (N1 + N2 + 1))) i, ?_⟩, ?_⟩⟩
            · intro i1 i2 hij
              induction i1 using Fin.cases with
              | zero =>
                induction i2 using Fin.cases with
                | zero => exact False.elim (hij rfl)
                | succ j2 =>
                  have hmem : (e2 (g2.toHom j2) : Fin (N1 + N2 + 1)) ∈ S2 := hT2_sub (e2 (g2.toHom j2)).2
                  have hmem' := (Finset.mem_filter.mp hmem).2
                  exact ⟨hmem'.1.symm, hmem'.2⟩
              | succ j1 =>
                induction i2 using Fin.cases with
                | zero =>
                  have hmem : (e2 (g2.toHom j1) : Fin (N1 + N2 + 1)) ∈ S2 := hT2_sub (e2 (g2.toHom j1)).2
                  have hmem' := (Finset.mem_filter.mp hmem).2
                  exact ⟨hmem'.1, fun h => hmem'.2 h.symm⟩
                | succ j2 =>
                  have hj : j1 ≠ j2 := fun heq => hij (congrArg Fin.succ heq)
                  have hadj := g2.toHom.map_rel (by simpa using hj)
                  have hinj : (e2 (g2.toHom j1) : Fin (N1 + N2 + 1)) ≠ (e2 (g2.toHom j2) : Fin (N1 + N2 + 1)) := by
                    intro heq
                    exact hj (g2.injective' (e2.injective (Subtype.ext heq)))
                  exact ⟨hinj, hadj.2⟩
            · intro i1 i2 hi
              induction i1 using Fin.cases with
              | zero =>
                induction i2 using Fin.cases with
                | zero => rfl
                | succ j2 =>
                  exfalso
                  have hmem : (e2 (g2.toHom j2) : Fin (N1 + N2 + 1)) ∈ S2 := hT2_sub (e2 (g2.toHom j2)).2
                  exact (Finset.mem_filter.mp hmem).2.1 hi.symm
              | succ j1 =>
                induction i2 using Fin.cases with
                | zero =>
                  exfalso
                  have hmem : (e2 (g2.toHom j1) : Fin (N1 + N2 + 1)) ∈ S2 := hT2_sub (e2 (g2.toHom j1)).2
                  exact (Finset.mem_filter.mp hmem).2.1 hi
                | succ j2 =>
                  exact congrArg Fin.succ (g2.injective' (e2.injective (Subtype.ext hi)))

private lemma one_le_diagonalRamsey {k : ℕ} (hk : 1 ≤ k) : 1 ≤ diagonalRamsey k := by
  obtain ⟨N0, hN0⟩ := finite_ramsey_aux (k + k) k k rfl
  have hmem := Nat.sInf_mem (s := {N : ℕ | ∀ C : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ}) ⟨N0, hN0⟩
  by_contra hlt
  have h0 : diagonalRamsey k = 0 := by omega
  change diagonalRamsey k ∈ _ at hmem
  rw [h0] at hmem
  rcases hmem (⊥ : SimpleGraph (Fin 0)) with h | h
  · obtain ⟨f⟩ := (h : Nonempty _)
    exact Fin.elim0 (f.toHom ⟨0, hk⟩)
  · obtain ⟨g⟩ := (h : Nonempty _)
    exact Fin.elim0 (g.toHom ⟨0, hk⟩)

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro hcauchy
  let f : ℕ → ℝ := fun k => Real.log (diagonalRamsey k : ℝ) / (k : ℝ)
  have hf_cauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hcauchy m
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN j k hj hk) hm
  obtain ⟨L', hL'⟩ := cauchySeq_tendsto_of_complete hf_cauchy
  refine ⟨Real.exp L', ?_⟩
  have hcont : Tendsto (fun k => Real.exp (f k)) atTop (𝓝 (Real.exp L')) :=
    (Real.continuous_exp.tendsto L').comp hL'
  refine hcont.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hpos : (0 : ℝ) < (diagonalRamsey k : ℝ) := by
    exact_mod_cast one_le_diagonalRamsey hk
  rw [Real.rpow_def_of_pos hpos, mul_one_div]
