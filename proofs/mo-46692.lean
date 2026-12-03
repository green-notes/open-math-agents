import OMAStatements.S_mo_46692

-- Problem: Riemannian structure on a unit sphere of a Banach space
-- Upstream: formal-conjectures statements/mo-46692.lean:0 (declaration OMA.S_mo_46692.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have h1 : ∀ z : ℝ, deriv (fun t : ℝ => (t ^ 2 + y ^ 2) / 2) z = z := by
    intro z
    have hd : HasDerivAt (fun t : ℝ => (t ^ 2 + y ^ 2) / 2) z z := by
      simpa using (((hasDerivAt_pow 2 z).add_const (y ^ 2)).div_const 2)
    exact hd.deriv
  have h2 : ∀ z : ℝ, deriv (fun t : ℝ => (x ^ 2 + t ^ 2) / 2) z = z := by
    intro z
    have hd : HasDerivAt (fun t : ℝ => (x ^ 2 + t ^ 2) / 2) z z := by
      simpa using (((hasDerivAt_const z (x ^ 2)).add (hasDerivAt_pow 2 z)).div_const 2)
    exact hd.deriv
  refine ⟨h1 x, h2 y, ?_, ?_⟩
  · simp [h1]
  · simp [h2]
