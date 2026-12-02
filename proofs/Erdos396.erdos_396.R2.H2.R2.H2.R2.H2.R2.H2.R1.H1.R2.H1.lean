import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H1 := by
  intro n p i hip hin hmod
  have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  rw [hmod] at hdiv
  refine ⟨n / p, ?_⟩
  omega
