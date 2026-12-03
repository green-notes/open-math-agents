import OMAStatements.S_mo_455721

-- Problem: The growth rate of the group Z[1/2] \rtimes Z
-- Upstream: formal-conjectures statements/mo-455721.lean:0 (declaration OMA.S_mo_455721.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  have hcard : OMA.S_mo_455721.ballOne.card = 5 := by
    have hinv1 : OMA.S_mo_455721.inverse (1, 0) = (-1, 0) := by
      simp [OMA.S_mo_455721.inverse]
    have hinv2 : OMA.S_mo_455721.inverse (0, 1) = (0, -1) := by
      simp [OMA.S_mo_455721.inverse]
    rw [OMA.S_mo_455721.ballOne, OMA.S_mo_455721.generators,
      Finset.image_insert, Finset.image_singleton, hinv1, hinv2]
    decide
  refine ⟨?_, hcard, ?_⟩
  · intro s hs
    simp only [OMA.S_mo_455721.generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;>
      simp [OMA.S_mo_455721.mul, OMA.S_mo_455721.inverse]
  · rw [hcard]
    norm_num
