import OMAStatements.S_mo_252607

-- Problem: Concentration of Sub-exponential random Vectors
-- Upstream: formal-conjectures statements/mo-252607.lean:0 (declaration OMA.S_mo_252607.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by
  intro Ω _ μ _ d X t B h
  have hset : {ω : Ω | ∃ i : Fin d, t ≤ |X i ω|} = ⋃ i : Fin d, {ω : Ω | t ≤ |X i ω|} := by
    ext ω
    simp
  rw [hset]
  calc
    μ.real (⋃ i : Fin d, {ω : Ω | t ≤ |X i ω|})
      ≤ ∑ i : Fin d, μ.real {ω : Ω | t ≤ |X i ω|} := MeasureTheory.measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => h i
    _ = (d : ℝ) * B := by simp
