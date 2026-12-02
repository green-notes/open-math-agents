import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1

/-!
Step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R2.H3.R1.H1.R1.H1.R1.H1.R1.H2.
Dilation monotonicity for the box statement.
Credit: @Antigravity
-/

open Real Filter MvPolynomial Erdos142 Set
open scoped BigOperators NNReal Topology Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro k hk s n Q P H H' _ hH'le hHP p hp a ha N hNprime hNinj hNratio hNexp f B S
    hf_range hf_ap ha_mean
  obtain ⟨q, d, M, u, w, P_poly, φ, L, hq, hM_bound, hM_exp, hd, hw_mono, hw_range,
    hP_supp, hφ_range, hφ_supp, hφ_lip, hL_log, hexp⟩ :=
    hHP p hp a ha N hNprime hNinj hNratio hNexp f hf_range hf_ap ha_mean
  refine ⟨q, d, M, u, w, P_poly, φ, L, hq, hM_bound, hM_exp, hd, hw_mono, hw_range,
    hP_supp, hφ_range, hφ_supp, hφ_lip, hL_log, ?_⟩
  have ha_nonneg : 0 ≤ a := le_trans (exp_pos (-p)).le ha
  have hHb : H' * a ≤ H * a := mul_le_mul_of_nonneg_right hH'le ha_nonneg
  refine le_trans hexp (Finset.expect_le_expect fun t _ => ?_)
  have htsum_nonneg : 0 ≤ ∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) - aeval
      (Sum.elim (fun j => ((t j).val : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ)))
      (P_poly i)) := tsum_nonneg fun z => (hφ_range _).1
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hHb _) htsum_nonneg
