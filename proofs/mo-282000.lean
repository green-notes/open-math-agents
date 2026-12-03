import OMAStatements.S_mo_282000

-- Problem: Complexity of tensor decomposition vector over $\Bbb F_q$ or $\Bbb Z$
-- Upstream: formal-conjectures statements/mo-282000.lean:0 (declaration OMA.S_mo_282000.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · rw [ha, zero_mul] at h
      rcases mul_eq_zero.mp h.symm with hb | hc
      · refine ⟨0, 1, c, d, ?_, ?_, ?_, ?_⟩ <;> simp [ha, hb]
      · refine ⟨b, d, 0, 1, ?_, ?_, ?_, ?_⟩ <;> simp [ha, hc]
    · refine ⟨1, c * a⁻¹, a, b, (one_mul a).symm, (one_mul b).symm, ?_, ?_⟩
      · rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
      · calc
          d = (a * d) * a⁻¹ := by rw [mul_comm a d, mul_assoc, mul_inv_cancel₀ ha, mul_one]
          _ = (b * c) * a⁻¹ := by rw [h]
          _ = c * a⁻¹ * b := by ring
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
