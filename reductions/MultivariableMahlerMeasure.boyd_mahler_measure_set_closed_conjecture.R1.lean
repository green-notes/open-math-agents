import FormalConjectures.Wikipedia.MultivariableMahlerMeasure

-- Reduction MultivariableMahlerMeasure.boyd_mahler_measure_set_closed_conjecture.R1 of Boyd's Closedness Conjecture
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R1

private lemma hasNoShortRelation_pow (B D : ℕ) (hBD : B + 2 ≤ D) (n : ℕ) :
    MultivariableMahlerMeasure.HasNoShortRelation B (fun j : Fin n => (D : ℤ) ^ (j : ℕ)) := by
  intro s hs hsum
  set S := Finset.univ.filter (fun j : Fin n => s j ≠ 0)
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hs
    ext j
    have hj : j ∉ S := hne ▸ Finset.notMem_empty j
    simpa [S] using hj
  set j₀ := S.min' hS
  have hsj₀ : s j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hlt_zero : ∀ j : Fin n, j < j₀ → s j = 0 := by
    intro j hj
    by_contra hne0
    exact absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩))
      (not_le_of_gt hj)
  have hD_pos : (0 : ℤ) < D := by omega
  have hpow_ne : (D : ℤ) ^ (j₀ : ℕ) ≠ 0 := pow_ne_zero _ (ne_of_gt hD_pos)
  have hdvd_sum : (D : ℤ) ^ ((j₀ : ℕ) + 1) ∣
      ∑ j ∈ Finset.univ.erase j₀, s j * (D : ℤ) ^ (j : ℕ) := by
    refine Finset.dvd_sum fun j hj => ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · simp [hlt_zero j hlt]
    · exact dvd_mul_of_dvd_right (pow_dvd_pow (D : ℤ) (Nat.succ_le_of_lt hgt)) _
  have hsplit : s j₀ * (D : ℤ) ^ (j₀ : ℕ) +
      ∑ j ∈ Finset.univ.erase j₀, s j * (D : ℤ) ^ (j : ℕ) = 0 := by
    rwa [← Finset.add_sum_erase Finset.univ (fun j => s j * (D : ℤ) ^ (j : ℕ))
      (Finset.mem_univ j₀)] at hsum
  have hdvd_term : (D : ℤ) ^ ((j₀ : ℕ) + 1) ∣ s j₀ * (D : ℤ) ^ (j₀ : ℕ) := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    exact dvd_neg.mpr hdvd_sum
  have hdvd : (D : ℤ) ∣ s j₀ := by
    rw [pow_succ'] at hdvd_term
    exact (mul_dvd_mul_iff_right hpow_ne).mp hdvd_term
  rcases hdvd with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    intro hk0
    apply hsj₀
    simp [hk, hk0]
  have hk_abs : 1 ≤ |k| := Int.one_le_abs hk_ne
  have hle_abs : (D : ℤ) ≤ |s j₀| := by
    rw [hk, abs_mul, abs_of_pos hD_pos]
    nlinarith
  exact ⟨j₀, by omega⟩

private lemma kronecker_exp_inj {n D : ℕ} (hD : 2 ≤ D)
    {d₁ d₂ : Fin n →₀ ℕ} (hd₁ : ∀ j, d₁ j < D) (hd₂ : ∀ j, d₂ j < D)
    (heq : ∑ j : Fin n, d₁ j * D ^ (j : ℕ) = ∑ j : Fin n, d₂ j * D ^ (j : ℕ)) :
    d₁ = d₂ := by
  by_contra hne
  set S := Finset.univ.filter (fun j : Fin n => d₁ j ≠ d₂ j)
  have hS : S.Nonempty := by
    by_contra hneS
    rw [Finset.not_nonempty_iff_eq_empty] at hneS
    apply hne
    ext j
    have hj : j ∉ S := hneS ▸ Finset.notMem_empty j
    simpa [S] using hj
  set j₀ := S.min' hS
  have hne_j₀ : d₁ j₀ ≠ d₂ j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hlt_eq : ∀ j : Fin n, j < j₀ → d₁ j = d₂ j := by
    intro j hj
    by_contra hneq
    exact absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩))
      (not_le_of_gt hj)
  have hsum_z : ∑ j : Fin n, ((d₁ j : ℤ) - (d₂ j : ℤ)) * (D : ℤ) ^ (j : ℕ) = 0 := by
    have hcast : (∑ j : Fin n, ((d₁ j : ℤ) * (D : ℤ) ^ (j : ℕ))) =
        ∑ j : Fin n, ((d₂ j : ℤ) * (D : ℤ) ^ (j : ℕ)) := by
      exact_mod_cast heq
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hcast
    simpa [sub_mul] using hcast
  have hD_pos : (0 : ℤ) < D := by omega
  have hpow_ne : (D : ℤ) ^ (j₀ : ℕ) ≠ 0 := pow_ne_zero _ (ne_of_gt hD_pos)
  have hdvd_sum : (D : ℤ) ^ ((j₀ : ℕ) + 1) ∣
      ∑ j ∈ Finset.univ.erase j₀, ((d₁ j : ℤ) - (d₂ j : ℤ)) * (D : ℤ) ^ (j : ℕ) := by
    refine Finset.dvd_sum fun j hj => ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · simp [hlt_eq j hlt]
    · exact dvd_mul_of_dvd_right (pow_dvd_pow (D : ℤ) (Nat.succ_le_of_lt hgt)) _
  have hsplit : ((d₁ j₀ : ℤ) - (d₂ j₀ : ℤ)) * (D : ℤ) ^ (j₀ : ℕ) +
      ∑ j ∈ Finset.univ.erase j₀, ((d₁ j : ℤ) - (d₂ j : ℤ)) * (D : ℤ) ^ (j : ℕ) = 0 := by
    rwa [← Finset.add_sum_erase Finset.univ
      (fun j => ((d₁ j : ℤ) - (d₂ j : ℤ)) * (D : ℤ) ^ (j : ℕ)) (Finset.mem_univ j₀)] at hsum_z
  have hdvd_term : (D : ℤ) ^ ((j₀ : ℕ) + 1) ∣
      ((d₁ j₀ : ℤ) - (d₂ j₀ : ℤ)) * (D : ℤ) ^ (j₀ : ℕ) := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    exact dvd_neg.mpr hdvd_sum
  have hdvd : (D : ℤ) ∣ (d₁ j₀ : ℤ) - (d₂ j₀ : ℤ) := by
    rw [pow_succ'] at hdvd_term
    exact (mul_dvd_mul_iff_right hpow_ne).mp hdvd_term
  rcases hdvd with ⟨k, hk⟩
  have h1 := hd₁ j₀
  have h2 := hd₂ j₀
  have hk_ne : k ≠ 0 := fun hk0 => hne_j₀ (by simp [hk0] at hk; omega)
  rcases le_or_gt (1 : ℤ) k with hk_pos | hk_lt
  · have : (D : ℤ) ≤ (D : ℤ) * k := le_mul_of_one_le_right (by omega) hk_pos
    omega
  · have hk_neg : k ≤ -1 := by omega
    have : (D : ℤ) * k ≤ -(D : ℤ) := by nlinarith
    omega

private lemma logMahlerMeasure_fin_one_eq_Icc (Q : MvPolynomial (Fin 1) ℂ) :
    MvPolynomial.logMahlerMeasure Q =
      ∫ t in Set.Icc (0 : ℝ) 1,
        Real.log ‖MvPolynomial.eval (fun _ => Complex.exp (2 * Real.pi * t * Complex.I)) Q‖ := by
  have hpre :
      MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Set.Icc (0 : ℝ) 1 =
        Set.Icc (0 : Fin 1 → ℝ) 1 := by
    ext θ
    simp [Pi.le_def]
  have hfun (θ : Fin 1 → ℝ) :
      Real.log ‖MvPolynomial.eval (MvPolynomial.torusPoint θ) Q‖ =
        Real.log ‖MvPolynomial.eval
          (fun _ => Complex.exp (2 * Real.pi * MeasurableEquiv.funUnique (Fin 1) ℝ θ * Complex.I)) Q‖ := by
    have htor : MvPolynomial.torusPoint θ =
        fun _ => Complex.exp (2 * Real.pi * MeasurableEquiv.funUnique (Fin 1) ℝ θ * Complex.I) := by
      ext j
      rw [Subsingleton.elim j 0]
      rfl
    rw [htor]
  unfold MvPolynomial.logMahlerMeasure
  simp_rw [hfun, ← hpre]
  exact MeasureTheory.MeasurePreserving.setIntegral_preimage_emb
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun t => Real.log ‖MvPolynomial.eval (fun _ => Complex.exp (2 * Real.pi * t * Complex.I)) Q‖)
    (Set.Icc 0 1)

private lemma kronecker_specialization {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (hP : P ≠ 0) (B : ℕ) :
    ∃ r : Fin n → ℤ, MultivariableMahlerMeasure.HasNoShortRelation B r ∧
      MultivariableMahlerMeasure.univariateSpecLogMahler
        (MvPolynomial.map (Int.castRingHom ℂ) P) r ∈ MultivariableMahlerMeasure.intLogMahlerSet 1 := by
  set D : ℕ := B + 2 + (P.support.sup fun d => Finset.univ.sup fun j : Fin n => d j) + 1
  have hBD : B + 2 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hd_lt : ∀ d ∈ P.support, ∀ j : Fin n, d j < D := by
    intro d hd j
    have hle1 : d j ≤ Finset.univ.sup fun i : Fin n => d i :=
      Finset.le_sup (f := fun i : Fin n => d i) (Finset.mem_univ j)
    have hle2 : (Finset.univ.sup fun i : Fin n => d i) ≤
        P.support.sup fun e => Finset.univ.sup fun i : Fin n => e i :=
      Finset.le_sup (f := fun e => Finset.univ.sup fun i : Fin n => e i) hd
    omega
  set r : Fin n → ℤ := fun j => (D : ℤ) ^ (j : ℕ)
  set expMap : (Fin n →₀ ℕ) → ℕ := fun d => ∑ j : Fin n, d j * D ^ (j : ℕ)
  set Q : MvPolynomial (Fin 1) ℤ :=
    ∑ d ∈ P.support, MvPolynomial.monomial (Finsupp.single 0 (expMap d)) (P.coeff d)
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hP
    intro hQ0
    have hcoeff : ∑ d ∈ P.support, (if expMap d = expMap d₀ then P.coeff d else 0) = 0 := by
      simpa [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] using
        congrArg (MvPolynomial.coeff (Finsupp.single 0 (expMap d₀))) hQ0
    have hterm : ∀ d ∈ P.support, d ≠ d₀ →
        (if expMap d = expMap d₀ then P.coeff d else 0) = 0 := by
      intro d hd hne
      rw [if_neg]
      intro hexp
      exact hne (kronecker_exp_inj hD2 (hd_lt d hd) (hd_lt d₀ hd₀) hexp)
    have hsum_eq : ∑ d ∈ P.support, (if expMap d = expMap d₀ then P.coeff d else 0) = P.coeff d₀ := by
      refine (Finset.sum_eq_single d₀ hterm (fun h => absurd hd₀ h)).trans ?_
      simp
    exact (MvPolynomial.mem_support_iff.mp hd₀) (hsum_eq.symm.trans hcoeff)
  refine ⟨r, hasNoShortRelation_pow B D hBD n, Q, hQ_ne, ?_⟩
  rw [logMahlerMeasure_fin_one_eq_Icc]
  unfold MultivariableMahlerMeasure.univariateSpecLogMahler
  congr 1
  ext t
  congr 2
  have hP_eval : MvPolynomial.eval (MvPolynomial.torusPoint (fun j => (r j : ℝ) * t))
      (MvPolynomial.map (Int.castRingHom ℂ) P) =
      ∑ d ∈ P.support, ((P.coeff d : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * t * Complex.I) ^ (expMap d) := by
    conv_lhs => rw [P.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, eq_intCast]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hterm_exp : ∀ j : Fin n,
        (MvPolynomial.torusPoint (fun j => (r j : ℝ) * t) j) ^ (d j) =
          Complex.exp (((d j * D ^ (j : ℕ) : ℕ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
      intro j
      unfold MvPolynomial.torusPoint
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [r]
      push_cast
      ring
    simp_rw [hterm_exp, ← Complex.exp_sum, ← Finset.sum_mul]
    rw [← Complex.exp_nat_mul]
    congr 2
    simp [expMap]
  have hQ_eval : MvPolynomial.eval (fun _ => Complex.exp (2 * Real.pi * t * Complex.I))
      (MvPolynomial.map (Int.castRingHom ℂ) Q) =
      ∑ d ∈ P.support, ((P.coeff d : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * t * Complex.I) ^ (expMap d) := by
    simp only [Q, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial, eq_intCast]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    rw [Finsupp.prod_single_index (by simp)]
  rw [hP_eval, hQ_eval]

def H1 : Prop :=
  ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℂ), P ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∃ B : ℕ, ∀ r : Fin n → ℤ, MultivariableMahlerMeasure.HasNoShortRelation B r →
      |MultivariableMahlerMeasure.univariateSpecLogMahler P r - MvPolynomial.logMahlerMeasure P| < ε

def H2 : Prop :=
  closure (MultivariableMahlerMeasure.intLogMahlerSet 1) ⊆ ⋃ n, MultivariableMahlerMeasure.intLogMahlerSet n

theorem main : H1 → H2 → type_of% @MultivariableMahlerMeasure.boyd_mahler_measure_set_closed_conjecture := by
  intro h1 h2
  rw [← closure_subset_iff_isClosed]
  refine Set.Subset.trans (closure_minimal ?_ isClosed_closure) h2
  intro m hm
  rw [Set.mem_iUnion] at hm
  rcases hm with ⟨n, P, hP, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨B, hB⟩ := h1 (MvPolynomial.map (Int.castRingHom ℂ) P)
    (by simpa using (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective).ne hP) ε hε
  obtain ⟨r, hr, hmem⟩ := kronecker_specialization P hP B
  refine ⟨MultivariableMahlerMeasure.univariateSpecLogMahler
    (MvPolynomial.map (Int.castRingHom ℂ) P) r, hmem, ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact hB r hr

end OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R1
