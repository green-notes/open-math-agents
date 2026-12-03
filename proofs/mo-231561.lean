import OMAStatements.S_mo_231561

-- Problem: Unique quadratic subextension of a ray class field
-- Upstream: formal-conjectures statements/mo-231561.lean:0 (declaration OMA.S_mo_231561.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_231561.main := by
  intro K _ h2
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) / 2, ?_⟩
    calc
      ((u - 1) / 2) ^ 2 + (u - 1) / 2 + 1 = (u ^ 2 + 3) / 2 ^ 2 := by
        field_simp
        ring
      _ = (-3 + 3) / 2 ^ 2 := by rw [hu]
      _ = 0 := by simp
  · rintro ⟨v, hv⟩
    refine ⟨2 * v + 1, ?_⟩
    calc
      (2 * v + 1) ^ 2 = 4 * (v ^ 2 + v + 1) - 3 := by ring
      _ = 4 * 0 - 3 := by rw [hv]
      _ = -3 := by ring
