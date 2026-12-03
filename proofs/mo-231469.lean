import OMAStatements.S_mo_231469

-- Problem: Using wavelets to capture the L^2 norm of f''
-- Upstream: formal-conjectures statements/mo-231469.lean:0 (declaration OMA.S_mo_231469.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have hsq : ∀ x : ℝ, (OMA.S_mo_231469.h x) ^ 2 = 1 / 2 := by
    intro x
    unfold OMA.S_mo_231469.h
    split_ifs <;> norm_num
  simp_rw [hsq]
  norm_num
