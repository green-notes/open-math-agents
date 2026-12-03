import OMAStatements.S_mo_76136

-- Problem: proving fast decrease of Fourier transforms
-- Upstream: formal-conjectures statements/mo-76136.lean:0 (declaration OMA.S_mo_76136.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  simpa using fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) (ω : ℂ)
