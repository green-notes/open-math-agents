import OMAReductions.R_oeis_a261628_R1

-- Step oeis-a261628.R1.H1: hypothesis H1 of reduction oeis-a261628.R1
-- Credit: @edward

open OMA.S_oeis_a261628

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private def isPrime83 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => n == p || n % p != 0)

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  intro p hp
  repeat' (rcases List.mem_cons.mp hp with rfl | hp; · norm_num)
  cases hp

private lemma prime_lt_89_mem {p : ℕ} (hp : Nat.Prime p) (h89 : p < 89) :
    p ∈ smallPrimes := by
  by_contra hmem
  have h2 : 2 ≤ p := hp.two_le
  have hnot : ∀ q ∈ ([2, 3, 5, 7] : List ℕ), p % q ≠ 0 := by
    intro q hq hmod
    have hqp : Nat.Prime q := by
      repeat' (rcases List.mem_cons.mp hq with rfl | hq; · norm_num)
      cases hq
    have hq_mem : q ∈ smallPrimes := by
      repeat' (rcases List.mem_cons.mp hq with rfl | hq; · decide)
      cases hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · exact hqp.ne_one rfl
    · exact hmem hq_mem
  have hmem_dec : (List.range 89).all (fun k =>
      !(decide (k % 2 ≠ 0) && decide (k % 3 ≠ 0) && decide (k % 5 ≠ 0) && decide (k % 7 ≠ 0)) ||
      decide (k < 2) || smallPrimes.contains k) = true := by decide
  have hk := List.all_eq_true.mp hmem_dec p (List.mem_range.mpr h89)
  have h2357 : (decide (p % 2 ≠ 0) && decide (p % 3 ≠ 0) && decide (p % 5 ≠ 0) && decide (p % 7 ≠ 0)) = true := by
    simp [hnot 2 (by simp), hnot 3 (by simp), hnot 5 (by simp), hnot 7 (by simp)]
  simp only [h2357, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_eq_mem] at hk
  rcases hk with hk | hk
  · omega
  · exact hmem hk

private lemma isPrime83_iff {n : ℕ} (hn : n < 7921) :
    isPrime83 n = true ↔ Nat.Prime n := by
  constructor
  · intro h
    simp only [isPrime83, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨h2, hall⟩
    by_contra hnp
    have hmf_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt89 : n.minFac < 89 := by nlinarith
    have hmf_mem := prime_lt_89_mem hmf_prime hmf_lt89
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_ne : n ≠ n.minFac := by
      intro heq; rw [heq] at hnp; exact hnp hmf_prime
    rcases hall n.minFac hmf_mem with heq | hmod
    · exact hmf_ne heq
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    simp only [isPrime83, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun p hmem => ?_⟩
    by_cases heq : n = p
    · exact Or.inl heq
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hpp : Nat.Prime p := smallPrimes_prime p hmem
      rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl
      · exact hpp.ne_one rfl
      · exact heq rfl

private def primes613 : List ℕ := (List.range 614).filter isPrime83

private def checkOne (n : ℕ) : Bool :=
  let npn := 2 - n % 2
  let k := Nat.log 2 (5 * n)
  let lhs_mul := (1000000 * (5 * n)) ^ 2
  let rhs_coeff := 2 * n * (k * 693147 * (5 * n) + 1000000 * (5 * n - 2 ^ k)) ^ 2
  primes613.any fun p =>
    p < 7921 &&
    n + (p * npn - 1) < 7921 &&
    isPrime83 p &&
    isPrime83 (n - (p * npn - 1)) &&
    isPrime83 (n + (p * npn - 1)) &&
    p ^ 2 * lhs_mul < rhs_coeff

private def checkAll : Bool :=
  (List.range 2994).all fun i => checkOne (i + 7)

private lemma checkAll_ok : checkAll = true := by
  decide +kernel

private lemma log_lower_bound {n : ℕ} (hn : 7 ≤ n) :
    let k := Nat.log 2 (5 * n)
    ((k * 693147 * (5 * n) + 1000000 * (5 * n - 2 ^ k) : ℕ) : ℝ) / ((1000000 * (5 * n) : ℕ) : ℝ)
      ≤ Real.log (5 * n : ℝ) := by
  intro k
  have h5n_pos : (0 : ℝ) < 5 * (n : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_le : 2 ^ k ≤ 5 * n := Nat.pow_log_le_self 2 (by omega)
  have hlog_eq : Real.log (5 * (n : ℝ)) =
      (k : ℝ) * Real.log 2 + Real.log ((5 * (n : ℝ)) / (2 : ℝ) ^ k) := by
    have hmul : 5 * (n : ℝ) = (2 : ℝ) ^ k * ((5 * (n : ℝ)) / (2 : ℝ) ^ k) := by field_simp
    conv_lhs => rw [hmul]
    rw [Real.log_mul h2k_pos.ne' (div_pos h5n_pos h2k_pos).ne', Real.log_pow]
  have hlog2 : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogr : 1 - (2 : ℝ) ^ k / (5 * (n : ℝ)) ≤ Real.log ((5 * (n : ℝ)) / (2 : ℝ) ^ k) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h5n_pos h2k_pos)
    simpa [inv_div] using h1
  have hsub : ((5 * n - 2 ^ k : ℕ) : ℝ) = 5 * (n : ℝ) - (2 : ℝ) ^ k := by
    rw [Nat.cast_sub h2k_le]; push_cast; rfl
  push_cast [hsub]
  have hD_pos : (0 : ℝ) < 1000000 * (5 * (n : ℝ)) := by positivity
  rw [div_le_iff₀ hD_pos]
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog2_mul : (k : ℝ) * 693147 * (5 * (n : ℝ)) ≤
      (k : ℝ) * Real.log 2 * (1000000 * (5 * (n : ℝ))) := by
    have h1 : (k : ℝ) * (693147 / 1000000) * (1000000 * (5 * (n : ℝ))) ≤
        (k : ℝ) * Real.log 2 * (1000000 * (5 * (n : ℝ))) := by
      gcongr
    linarith
  have hlogr_mul : 1000000 * (5 * (n : ℝ) - (2 : ℝ) ^ k) ≤
      Real.log ((5 * (n : ℝ)) / (2 : ℝ) ^ k) * (1000000 * (5 * (n : ℝ))) := by
    have h1 : (1 - (2 : ℝ) ^ k / (5 * (n : ℝ))) * (1000000 * (5 * (n : ℝ))) ≤
        Real.log ((5 * (n : ℝ)) / (2 : ℝ) ^ k) * (1000000 * (5 * (n : ℝ))) := by
      gcongr
    have h2 : (1 - (2 : ℝ) ^ k / (5 * (n : ℝ))) * (1000000 * (5 * (n : ℝ))) =
        1000000 * (5 * (n : ℝ) - (2 : ℝ) ^ k) := by
      field_simp
    linarith
  have hcomb : Real.log (5 * (n : ℝ)) =
      (k : ℝ) * Real.log 2 + Real.log ((5 * (n : ℝ)) / (2 : ℝ) ^ k) := by
    simpa using hlog_eq
  rw [hcomb, add_mul]
  linarith

theorem OMA.solution : OMA.R_oeis_a261628_R1.H1 := by
  intro n hn6 hn3000
  have hmem : n - 7 ∈ List.range 2994 := List.mem_range.mpr (by omega)
  have hok := List.all_eq_true.mp checkAll_ok (n - 7) hmem
  have hnp : n - 7 + 7 = n := by omega
  rw [hnp] at hok
  simp only [checkOne, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨p, _, ⟨⟨⟨⟨⟨hp_lt, hadd_lt⟩, hp_pr⟩, hsub_pr⟩, hadd_pr⟩, hineq⟩⟩
  have hp_prime : p.Prime := (isPrime83_iff hp_lt).mp hp_pr
  have hsub_prime : (n - (p * np n - 1)).Prime := (isPrime83_iff (by omega)).mp hsub_pr
  have hadd_prime : (n + (p * np n - 1)).Prime := (isPrime83_iff hadd_lt).mp hadd_pr
  refine ⟨p, hp_prime, ?_, hsub_prime, hadd_prime⟩
  set k := Nat.log 2 (5 * n)
  set num := k * 693147 * (5 * n) + 1000000 * (5 * n - 2 ^ k)
  set den := 1000000 * (5 * n)
  have hden_pos : (0 : ℝ) < (den : ℝ) := by positivity
  have hnum_nonneg : (0 : ℝ) ≤ (num : ℝ) := by positivity
  have hlog_lb : (num : ℝ) / (den : ℝ) ≤ Real.log (5 * n : ℝ) := log_lower_bound (by omega)
  have hineq_r : (p : ℝ) ^ 2 * (den : ℝ) ^ 2 < 2 * (n : ℝ) * (num : ℝ) ^ 2 := by
    exact_mod_cast hineq
  have hsq1 : (p : ℝ) ^ 2 < 2 * (n : ℝ) * ((num : ℝ) / (den : ℝ)) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hden_pos)]
    exact hineq_r
  have hsq2 : 2 * (n : ℝ) * ((num : ℝ) / (den : ℝ)) ^ 2 ≤ 2 * (n : ℝ) * (Real.log (5 * n : ℝ)) ^ 2 := by
    have h0 : 0 ≤ (num : ℝ) / (den : ℝ) := div_nonneg hnum_nonneg hden_pos.le
    gcongr
  have hlog_pos : 0 < Real.log (5 * (n : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < 5 * n by omega)
  have hsqrt_sq : (Real.sqrt (2 * (n : ℝ)) * Real.log (5 * (n : ℝ))) ^ 2 =
      2 * (n : ℝ) * (Real.log (5 * (n : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsq_lt : (p : ℝ) ^ 2 < (Real.sqrt (2 * (n : ℝ)) * Real.log (5 * (n : ℝ))) ^ 2 := by
    rw [hsqrt_sq]
    exact hsq1.trans_le hsq2
  have hrhs_pos : 0 < Real.sqrt (2 * (n : ℝ)) * Real.log (5 * (n : ℝ)) := by
    have : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos this hlog_pos
  have habs := sq_lt_sq.mp hsq_lt
  rw [abs_of_nonneg (Nat.cast_nonneg p), abs_of_nonneg hrhs_pos.le] at habs
  exact habs
