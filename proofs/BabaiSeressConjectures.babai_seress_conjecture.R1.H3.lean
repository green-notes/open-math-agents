import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_R1

/-!
# Proof of `BabaiSeressConjectures.babai_seress_conjecture.R1.H3`

Any finite non-abelian group `G` has `4 ≤ Fintype.card G` and `groupDiam G ≤ Fintype.card G`.
Combined with `Fintype.card G ≤ MonsterOrder < (4 / 3) ^ 540` and `4 / 3 ≤ Real.log 4`,
the polylogarithmic bound holds with `C = 540`.
-/

-- Step BabaiSeressConjectures.babai_seress_conjecture.R1.H3:
-- hypothesis H3 of reduction BabaiSeressConjectures.babai_seress_conjecture.R1
-- Credit: @green-notes

private lemma cayley_reachable {G : Type} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (u v : G) :
    (BabaiSeressConjectures.cayleyGraph S).Reachable u v := by
  have hmem : u⁻¹ * v ∈ Subgroup.closure S := by rw [hS]; trivial
  have hact : ∀ g ∈ Subgroup.closure S, ∀ x : G,
      (BabaiSeressConjectures.cayleyGraph S).Reachable x (x * g) := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ x : G, (BabaiSeressConjectures.cayleyGraph S).Reachable x (x * g))
      ?_ ?_ ?_ ?_ hg
    · intro s hs x
      by_cases hs1 : s = 1
      · subst hs1; simp [SimpleGraph.Reachable.refl]
      · refine SimpleGraph.Adj.reachable ?_
        simp only [BabaiSeressConjectures.cayleyGraph, SimpleGraph.fromRel_adj]
        refine ⟨fun h => hs1 (mul_left_cancel (h.symm.trans (mul_one x).symm)), Or.inl ?_⟩
        simp [hs]
    · intro x; simp [SimpleGraph.Reachable.refl]
    · intro a b _ _ iha ihb x
      rw [← mul_assoc]
      exact (iha x).trans (ihb (x * a))
    · intro a _ iha x
      have h1 := (iha (x * a⁻¹)).symm
      simpa [mul_assoc] using h1
  simpa [mul_inv_cancel_left] using hact (u⁻¹ * v) hmem u

private lemma groupDiam_le_card {G : Type} [Group G] [Fintype G] :
    BabaiSeressConjectures.groupDiam G ≤ Fintype.card G := by
  classical
  unfold BabaiSeressConjectures.groupDiam
  apply csSup_le
  · exact ⟨(BabaiSeressConjectures.cayleyGraph Set.univ).diam, Set.univ, Subgroup.closure_univ, rfl⟩
  · rintro d ⟨S, hS, rfl⟩
    obtain ⟨u, v, huv⟩ := (BabaiSeressConjectures.cayleyGraph S).exists_dist_eq_diam
    rw [← huv]
    obtain ⟨w⟩ := cayley_reachable hS u v
    exact (SimpleGraph.dist_le w.toPath.1).trans w.toPath.2.length_lt.le

private lemma four_le_card_nonabelian {G : Type} [Group G] [Fintype G]
    (h : ∃ a b : G, a * b ≠ b * a) : 4 ≤ Fintype.card G := by
  obtain ⟨a, b, hab⟩ := h
  have ha1 : a ≠ 1 := by rintro rfl; exact hab (by simp)
  have hb1 : b ≠ 1 := by rintro rfl; exact hab (by simp)
  have hab_ne : a ≠ b := by rintro rfl; exact hab rfl
  have hmul1 : a * b ≠ 1 := fun h1 =>
    hab (h1.trans (mul_eq_one_iff_inv_eq.mpr (mul_eq_one_iff_eq_inv.mp h1).symm).symm)
  have hmula : a * b ≠ a := fun h1 => hb1 (mul_left_cancel (h1.trans (mul_one a).symm))
  have hmulb : a * b ≠ b := fun h1 => ha1 (mul_right_cancel (h1.trans (one_mul b).symm))
  classical
  have hcard : ({(1 : G), a, b, a * b} : Finset G).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hmulb.symm]
    · simp [hab_ne, hmula.symm]
    · simp [ha1.symm, hb1.symm, hmul1.symm]
  rw [← hcard]
  exact Finset.card_le_univ _

private lemma log_four_ge : (4 / 3 : ℝ) ≤ Real.log 4 := by
  have hexp_eq : Real.exp 4 = Real.exp 1 ^ 4 := by
    conv_lhs => rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have hexp4 : Real.exp 4 < (4 : ℝ) ^ 3 := by
    rw [hexp_eq]
    calc Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := by
          gcongr
          exact Real.exp_one_lt_d9
      _ < (4 : ℝ) ^ 3 := by norm_num
  have hlog : (4 : ℝ) < 3 * Real.log 4 := by
    have h := Real.log_lt_log (Real.exp_pos 4) hexp4
    rw [Real.log_exp, Real.log_pow] at h
    norm_num at h
    exact h
  linarith

theorem OMA.solution : OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1.H3 := by
  refine ⟨540, fun G _ _ _ hna hcard => ?_⟩
  have h4 : (4 : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast four_le_card_nonabelian hna
  have hlog_ge : (4 / 3 : ℝ) ≤ Real.log (Fintype.card G : ℝ) :=
    log_four_ge.trans (Real.log_le_log (by norm_num) h4)
  have hpow3 : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 := by norm_num
  have hpow180 : (808017424794512875886459904961710757005754368000000000 : ℝ) ≤
      (2 : ℝ) ^ 180 := by norm_num
  calc (BabaiSeressConjectures.groupDiam G : ℝ)
      ≤ (Fintype.card G : ℝ) := by exact_mod_cast (groupDiam_le_card (G := G))
    _ ≤ (808017424794512875886459904961710757005754368000000000 : ℝ) := by exact_mod_cast hcard
    _ ≤ (2 : ℝ) ^ 180 := hpow180
    _ ≤ ((4 / 3 : ℝ) ^ 3) ^ 180 := pow_le_pow_left₀ (by norm_num) hpow3 180
    _ = (4 / 3 : ℝ) ^ 540 := by rw [← pow_mul]
    _ ≤ (Real.log (Fintype.card G : ℝ)) ^ 540 := pow_le_pow_left₀ (by norm_num) hlog_ge 540
