import OMAStatements.S_mo_177761

-- Problem: Existence of roots of high order polynomial over finite fields
-- Upstream: formal-conjectures statements/mo-177761.lean:0 (declaration OMA.S_mo_177761.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  let q : ℕ := Fintype.card K
  let Q : K[X] := X ^ q - X
  have hq_gt : 1 < q := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hlt_deg : (X : K[X]).natDegree < (X ^ q : K[X]).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    exact hq_gt
  have hQ_deg : Q.natDegree = q := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_deg, Polynomial.natDegree_X_pow]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQ_deg
    omega
  have hQ_root : ∀ a : K, Q.eval a = 0 := by
    intro a
    change (X ^ q - X : K[X]).eval a = 0
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    by_cases ha : a = 0
    · rw [ha, zero_pow (by omega)]
    · have hcardu : Fintype.card Kˣ = q - 1 := by convert Fintype.card_units (α := K)
      have hu : (Units.mk0 a ha) ^ (q - 1) = 1 := by
        rw [← hcardu]
        exact pow_card_eq_one
      have hv := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_one] at hv
      change a ^ (q - 1) = 1 at hv
      have hq_eq : q = (q - 1) + 1 := by omega
      rw [hq_eq, pow_succ, hv, one_mul]
  constructor
  · rintro ⟨a, ha⟩
    change 0 < (gcd f Q).natDegree
    have hdvd_f : X - C a ∣ f := Polynomial.dvd_iff_isRoot.mpr ha
    have hdvd_Q : X - C a ∣ Q := Polynomial.dvd_iff_isRoot.mpr (hQ_root a)
    have hdvd_g : X - C a ∣ gcd f Q := dvd_gcd hdvd_f hdvd_Q
    have hg_ne : gcd f Q ≠ 0 := by
      intro hg0
      have hQ0 : Q = 0 := zero_dvd_iff.mp (hg0 ▸ gcd_dvd_right f Q)
      exact hQ_ne hQ0
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_g hg_ne
    rw [Polynomial.natDegree_X_sub_C] at hdeg_le
    omega
  · intro hg_pos
    change 0 < (gcd f Q).natDegree at hg_pos
    by_contra hno
    have hno' : ∀ a : K, f.eval a ≠ 0 := fun a ha => hno ⟨a, ha⟩
    let P : K[X] := ∏ a : K, (X - C a)
    have hP_coprime_f : IsCoprime P f := by
      refine IsCoprime.prod_left fun a _ => ?_
      have hne : f.eval a ≠ 0 := hno' a
      have hmod := Polynomial.modByMonic_add_div f (X - C a)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hmod
      refine ⟨-(f /ₘ (X - C a)) * C (f.eval a)⁻¹, C (f.eval a)⁻¹, ?_⟩
      calc
        -(f /ₘ (X - C a)) * C (f.eval a)⁻¹ * (X - C a) + C (f.eval a)⁻¹ * f
            = C (f.eval a)⁻¹ * (f - (X - C a) * (f /ₘ (X - C a))) := by ring
        _ = C (f.eval a)⁻¹ * C (f.eval a) := by
            congr 1
            exact (eq_sub_of_add_eq hmod).symm
        _ = C ((f.eval a)⁻¹ * f.eval a) := (map_mul C _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
    have hP_dvd_Q : P ∣ Q := by
      refine Finset.prod_dvd_of_coprime ?_ (fun a _ => Polynomial.dvd_iff_isRoot.mpr (hQ_root a))
      intro a _ b _ hab
      refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
      calc
        C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
            = C (b - a)⁻¹ * C (b - a) := by
              rw [map_sub]
              ring
        _ = C ((b - a)⁻¹ * (b - a)) := (map_mul C _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]
    have hP_ne : P ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun a _ => Polynomial.X_sub_C_ne_zero a
    have hP_deg : P.natDegree = q := by
      change (∏ a : K, (X - C a)).natDegree = Fintype.card K
      rw [Polynomial.natDegree_prod _ _ (fun a _ => Polynomial.X_sub_C_ne_zero a)]
      simp
    rcases hP_dvd_Q with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0, mul_zero] at hr
      exact hQ_ne hr
    have hr_deg : r.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul hP_ne hr_ne
      rw [← hr, hQ_deg, hP_deg] at hmul
      omega
    have hr_eq : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
    have hrc_ne : r.coeff 0 ≠ 0 := by
      intro hc0
      rw [hc0, map_zero] at hr_eq
      exact hr_ne hr_eq
    have hQ_dvd_P : Q ∣ P := by
      refine ⟨C (r.coeff 0)⁻¹, ?_⟩
      calc
        P = P * 1 := (mul_one P).symm
        _ = P * (C (r.coeff 0) * C (r.coeff 0)⁻¹) := by
            rw [← map_mul, mul_inv_cancel₀ hrc_ne, map_one]
        _ = (P * r) * C (r.coeff 0)⁻¹ := by rw [← hr_eq]; ring
        _ = Q * C (r.coeff 0)⁻¹ := by rw [← hr]
    have hg_dvd_P : gcd f Q ∣ P := dvd_trans (gcd_dvd_right f Q) hQ_dvd_P
    have hP_coprime_g : IsCoprime P (gcd f Q) := by
      rcases hP_coprime_f with ⟨u, v, huv⟩
      rcases gcd_dvd_left f Q with ⟨k, hk⟩
      refine ⟨u, v * k, ?_⟩
      calc
        u * P + v * k * gcd f Q = u * P + v * (gcd f Q * k) := by ring
        _ = u * P + v * f := by rw [← hk]
        _ = 1 := huv
    have hg_unit : IsUnit (gcd f Q) := IsCoprime.isUnit_of_dvd' hP_coprime_g hg_dvd_P dvd_rfl
    have hg_deg0 : (gcd f Q).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hg_unit
    omega
