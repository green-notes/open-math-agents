import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H2 := by
  intro n p i hin ⟨q, hq⟩ hpq
  have h1 : p ≤ 2 * q := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · rwa [hq, Nat.mul_div_cancel_left q hp] at hpq
  nlinarith [Nat.sub_le n i]
