import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1

open Finset OMA.S_wpc_smale_6_central_configurations

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R1.H1 := by
  intro hnorm n m hm hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  set M : ℝ := ∑ i : Fin (k + 3), m i
  have hM_pos : 0 < M :=
    Finset.sum_pos (fun i _ => hm i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  let m' : Fin (k + 3) → ℝ := fun i => m i / M
  have hm' : ∀ i, 0 < m' i := fun i => div_pos (hm i) hM_pos
  have hsum' : ∑ i : Fin (k + 3), m' i = 1 := by
    simp only [m', ← Finset.sum_div]
    exact div_self hM_ne
  obtain ⟨T, hT⟩ := hnorm k m' hm' hsum'
  refine ⟨T, fun q hq => ?_⟩
  rcases hq with ⟨hq_inj, l, hq_eq⟩
  let i0 : Fin (k + 3) := ⟨0, by omega⟩
  let i1 : Fin (k + 3) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have h01 : (0 : Fin (k + 3)) = i0 := rfl
  have h11 : (1 : Fin (k + 3)) = i1 := by
    ext
    simp [i1, Nat.mod_eq_of_lt (show 1 < k + 3 by omega)]
  set a : ℂ := q 1 - q 0
  set b : ℂ := q 0
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hq10 : q 1 = q 0 := sub_eq_zero.mp ha0
    have h10 : (1 : Fin (k + 3)) = 0 := hq_inj hq10
    rw [h01, h11] at h10
    exact hi01 h10.symm
  let p : Fin (k + 3) → ℂ := fun i => a⁻¹ * (q i - b)
  have hp0 : p 0 = 0 := by simp [p, b]
  have hp1 : p 1 = 1 := by
    simp only [p, b]
    exact inv_mul_cancel₀ ha_ne
  have hq_ab : ∀ i, q i = a * p i + b := by
    intro i
    simp only [p]
    rw [← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul, sub_add_cancel]
  have hp_inj : Function.Injective p := by
    intro i j hij
    have h1 : q i = q j := by
      rw [hq_ab i, hq_ab j, hij]
    exact hq_inj h1
  have hcom : centreOfMass m' p = a⁻¹ * (centreOfMass m q - b) := by
    unfold centreOfMass
    rw [hsum', inv_one, one_smul]
    have hsum_split :
        ∑ j : Fin (k + 3), m' j • p j =
          a⁻¹ * (∑ j : Fin (k + 3), m' j • q j - (∑ j : Fin (k + 3), m' j) • b) := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [p, Complex.real_smul]
      ring
    rw [hsum_split, hsum', one_smul]
    congr 1
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [m', div_eq_inv_mul, mul_smul]
    rfl
  have hp_cc : IsCentralConfiguration m' p := by
    refine ⟨hp_inj, l * ‖a‖ ^ 3 / M, fun i => ?_⟩
    have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    have hna_ne : ‖a‖ ≠ 0 := ne_of_gt hna_pos
    have hlhs :
        ∑ j ∈ univ.erase i, (m' j / ‖p j - p i‖ ^ 3) • (p j - p i) =
          (‖a‖ ^ 3 / M) • (a⁻¹ * ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)) := by
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdiff : p j - p i = a⁻¹ * (q j - q i) := by
        simp only [p]
        ring
      rw [hdiff, norm_mul, norm_inv, mul_pow, inv_pow]
      simp only [m', Complex.real_smul]
      push_cast
      have hM_c : (M : ℂ) ≠ 0 := by exact_mod_cast hM_ne
      have hna_c : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hna_ne
      field_simp
    rw [hlhs, hq_eq i, hcom]
    have hsub : p i - a⁻¹ * (centreOfMass m q - b) = a⁻¹ * (q i - centreOfMass m q) := by
      simp only [p]
      ring
    rw [hsub]
    simp only [Complex.real_smul]
    push_cast
    ring
  exact ⟨p, hT p hp_cc hp0 hp1, a, b, ha_ne, hq_ab⟩
