import FormalConjectures.Paper.PudlakFiniteDomainConjectures

-- Reduction PudlakFiniteDomain.sat_no_p_optimal_proof_system.R1 of SAT has no p-optimal proof system
-- Credit: @green-notes
-- Splits Pudlak's SAT conjecture into the Kobler-Messner-Toran (2003) many-one pullback of p-optimal proof systems (H1) and the core existence of a nonempty NP language without a p-optimal proof system (H2).

namespace OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R1

def H1 : Prop :=
  ∀ L₁ L₂ : ComplexityTheory.DecisionProblem,
    PudlakFiniteDomain.ManyOneReducible L₁ L₂ →
    (∃ y₀ : List Bool, L₁ y₀ = true) →
    (∃ P : List Bool → List Bool, PudlakFiniteDomain.IsPOptimalProofSystem L₂ P) →
    ∃ P' : List Bool → List Bool, PudlakFiniteDomain.IsPOptimalProofSystem L₁ P'

def H2 : Prop :=
  ∃ L₀ : ComplexityTheory.DecisionProblem,
    L₀ ∈ ComplexityTheory.NP ∧
    (∃ y₀ : List Bool, L₀ y₀ = true) ∧
    ¬∃ P : List Bool → List Bool, PudlakFiniteDomain.IsPOptimalProofSystem L₀ P

theorem main : H1 → H2 → type_of% @PudlakFiniteDomain.sat_no_p_optimal_proof_system := by
  intro h1 h2 L hL hP
  obtain ⟨L₀, hL₀_mem, hne, hno⟩ := h2
  exact hno (h1 L₀ L (hL.2 L₀ hL₀_mem) hne hP)

end OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R1
