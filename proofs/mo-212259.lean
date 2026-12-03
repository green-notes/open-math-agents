import OMAStatements.S_mo_212259

-- Problem: integral schur function over standard simplex
-- Upstream: formal-conjectures statements/mo-212259.lean:0 (declaration OMA.S_mo_212259.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    field_simp
    ring
  · have hfn : (fun t : ℝ => t + (1 - t)) = (fun _ : ℝ => (1 : ℝ)) := by
      ext t
      ring
    rw [hfn]
    simp
