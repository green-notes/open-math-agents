import OMAStatements.S_mo_224714

-- Problem: decomposing a complete bipartite graph into a tree and an independent set
-- Upstream: formal-conjectures statements/mo-224714.lean:0 (declaration OMA.S_mo_224714.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  refine ⟨?_, ?_⟩
  · have h_eq : (completeBipartiteGraph A B).induce (OMA.S_mo_224714.treePart a) =
        SimpleGraph.starGraph ⟨Sum.inl a, Or.inl rfl⟩ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · simp
      · cases y with
        | inl _ => simp at hy
        | inr b => simp; intro h; cases h
      · cases x with
        | inl _ => simp at hx
        | inr b => simp; intro h; cases h
      · cases x with
        | inl _ => simp at hx
        | inr b₁ =>
          cases y with
          | inl _ => simp at hy
          | inr b₂ => simp; intro _; constructor <;> intro h <;> cases h
    rw [h_eq]
    exact SimpleGraph.isTree_starGraph _
  · intro x hx y hy hadj
    dsimp only [OMA.S_mo_224714.treePart] at hx hy
    rw [Set.mem_ofPred_eq, not_or] at hx hy
    rcases hadj with ⟨_, h⟩ | ⟨h, _⟩
    · exact hy.2 h
    · exact hx.2 h
