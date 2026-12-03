import OMAStatements.S_mo_269021

-- Problem: How well can a rotation separate lattice vectors of equal norm in Z^d?
-- Upstream: formal-conjectures statements/mo-269021.lean:0 (declaration OMA.S_mo_269021.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨fun x y => ?_, fun k hk => ?_⟩
  · dsimp [OMA.S_mo_269021.rot]
    ring
  · refine ⟨?_, ?_, ?_⟩
    · dsimp [OMA.S_mo_269021.rot]
      ext <;> ring
    · ring
    · intro h
      have h2 := congrArg Prod.snd h
      dsimp at h2
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      linarith
