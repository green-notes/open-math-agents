import OMAReductions.R_oeis_a357039_R1

open OMA.S_oeis_a357039

private def isPrime200 (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 14).all (fun d => d * d > p || p % d != 0)

private theorem isPrime200_sound {p : ℕ} (hp200 : p ≤ 200) (h : isPrime200 p = true) :
    p.Prime := by
  simp only [isPrime200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
  have hm_lt : p.minFac < 16 := by nlinarith
  have hm_mem : p.minFac ∈ List.range' 2 14 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod

private theorem prime_primeFactors {p : ℕ} (hp : p.Prime) : p.primeFactors = {p} := by
  ext r
  simp only [Nat.mem_primeFactors, Finset.mem_singleton, ne_eq]
  constructor
  · rintro ⟨hr, hrp, _⟩
    exact (hp.eq_one_or_self_of_dvd r hrp).resolve_left hr.ne_one
  · rintro rfl
    exact ⟨hp, dvd_rfl, hp.ne_zero⟩

private theorem prime_fac_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    q.factorization p = 0 := by
  rw [← Finsupp.notMem_support_iff, Nat.support_factorization, prime_primeFactors hq,
    Finset.mem_singleton]
  exact hne

private theorem ad_sq {p : ℕ} (hp : p.Prime) : ad (p * p) = 2 * p := by
  unfold ad
  have hne : p * p ≠ 0 := Nat.mul_ne_zero hp.ne_zero hp.ne_zero
  have hpf : (p * p).primeFactors = {p} := by
    rw [← sq, Nat.primeFactors_pow p (by decide : 2 ≠ 0), prime_primeFactors hp]
  rw [hpf, Finset.sum_singleton, Nat.mul_div_cancel_left p hp.pos]
  rw [← sq, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    hp.factorization_self, mul_one, mul_comm]

private theorem ad_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ad (p * q) = p + q := by
  unfold ad
  have hne : p ≠ q := hpq.ne
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, prime_primeFactors hp, prime_primeFactors hq]
    rfl
  rw [hpf, Finset.sum_pair hne]
  have hfp : (p * q).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
      hp.factorization_self, prime_fac_zero hp hq hne, add_zero]
  have hfq : (p * q).factorization q = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
      prime_fac_zero hq hp hne.symm, hq.factorization_self, zero_add]
  rw [hfp, hfq, mul_one, mul_one, Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos]
  ring

private def wits357039 : List (ℕ × ℕ × ℕ) :=
  [(2, 2, 2), (3, 3, 3), (4, 3, 5), (5, 5, 5), (6, 5, 7), (7, 7, 7), (8, 3, 13), (9, 5, 13), (10, 3, 17), (11, 11, 11), (12, 5, 19), (13, 13, 13), (14, 5, 23), (15, 7, 23), (16, 3, 29), (17, 17, 17), (18, 5, 31), (19, 19, 19), (20, 3, 37), (21, 5, 37), (22, 3, 41), (23, 23, 23), (24, 5, 43), (25, 3, 47), (26, 5, 47), (27, 7, 47), (28, 3, 53), (29, 29, 29), (30, 7, 53), (31, 31, 31), (32, 3, 61), (33, 5, 61), (34, 7, 61), (35, 3, 67), (36, 5, 67), (37, 37, 37), (38, 3, 73), (39, 5, 73), (40, 7, 73), (41, 41, 41), (42, 5, 79), (43, 43, 43), (44, 5, 83), (45, 7, 83), (46, 3, 89), (47, 47, 47), (48, 7, 89), (49, 19, 79), (50, 3, 97), (51, 5, 97), (52, 3, 101), (53, 53, 53), (54, 5, 103), (55, 3, 107), (56, 3, 109), (57, 5, 109), (58, 3, 113), (59, 59, 59), (60, 7, 113), (61, 61, 61), (62, 11, 113), (63, 13, 113), (64, 19, 109), (65, 3, 127), (66, 5, 127), (67, 67, 67), (68, 5, 131), (69, 7, 131), (70, 3, 137), (71, 71, 71), (72, 5, 139), (73, 73, 73), (74, 11, 137), (75, 11, 139), (76, 3, 149), (77, 3, 151), (78, 5, 151), (79, 79, 79), (80, 3, 157), (81, 5, 157), (82, 7, 157), (83, 83, 83), (84, 5, 163), (85, 3, 167), (86, 5, 167), (87, 7, 167), (88, 3, 173), (89, 89, 89), (90, 7, 173), (91, 3, 179), (92, 3, 181), (93, 5, 181), (94, 7, 181), (95, 11, 179), (96, 11, 181), (97, 97, 97), (98, 3, 193), (99, 5, 193), (100, 3, 197)]

private def ok357039 (t : ℕ × ℕ × ℕ) : Bool :=
  let (n, p, q) := t
  p ≤ q && p + q == 2 * n && q ≤ 200 && isPrime200 p && isPrime200 q

private theorem wits_fst : wits357039.map Prod.fst = List.range' 2 99 := by
  set_option maxRecDepth 4096 in
  decide

private theorem wits_ok : wits357039.all ok357039 = true := by
  set_option maxRecDepth 4096 in
  decide

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hn1 hn2
  have hm : n ∈ List.range' 2 99 := List.mem_range'.mpr ⟨n - 2, by omega, by omega⟩
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨n', p, q⟩, ht, hEq⟩ := hm
  dsimp at hEq
  subst hEq
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [ok357039, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨hpq, hsum⟩, hq200⟩, hp_ok⟩, hq_ok⟩
  have hp_prime := isPrime200_sound (by omega) hp_ok
  have hq_prime := isPrime200_sound hq200 hq_ok
  by_cases heq : p = q
  · subst heq
    refine ⟨p * p, ?_⟩
    rw [ad_sq hp_prime]
    omega
  · refine ⟨p * q, ?_⟩
    rw [ad_mul_primes hp_prime hq_prime (by omega), hsum]
