import OMAStatements.S_mo_378439

-- Problem: Harmonic functions in upper half plane
-- Upstream: formal-conjectures statements/mo-378439.lean:0 (declaration OMA.S_mo_378439.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_378439.main := by
  intro x y
  simp [OMA.S_mo_378439.u]
