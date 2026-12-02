import OMAReductions.R_oeis_a341861_R1

private def smallPrimes_341861 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def isPrime_341861 (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes_341861.all (fun d => d * d > p || p % d != 0)

private theorem isPrime200_341861_iff {p : ℕ} (hp : p ≤ 74) :
    (2 ≤ p && (List.range' 2 73).all (fun d => d * d > p || p % d != 0)) = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    by_contra hnp
    have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hm_dvd := Nat.minFac_dvd p
    have hm_sq : p.minFac * p.minFac ≤ p := by
      simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
    have hm_lt : p.minFac < 75 := by nlinarith
    have hm_mem : p.minFac ∈ List.range' 2 73 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
    have hc := h.2 p.minFac hm_mem
    have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
    rcases hc with hgt | hne
    · omega
    · exact hne hmod
  · intro hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    rw [List.mem_range'] at hd
    by_cases hgt : p < d * d
    · left; exact hgt
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hdd : d * d ≤ p := Nat.le_of_not_lt hgt
      have hp2 : 2 ≤ p := hp.two_le
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith

private theorem smallPrimes_341861_complete {q : ℕ} (hq_le : q ≤ 74) (hq : q.Prime) :
    q ∈ smallPrimes_341861 := by
  have hall : ((List.range 75).filter (fun p => 2 ≤ p && (List.range' 2 73).all (fun d => d * d > p || p % d != 0))).all (fun d => d ∈ smallPrimes_341861) = true := by
    set_option maxRecDepth 4096 in
    decide
  have hmem : q ∈ (List.range 75).filter (fun p => 2 ≤ p && (List.range' 2 73).all (fun d => d * d > p || p % d != 0)) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, (isPrime200_341861_iff hq_le).mpr hq⟩
  simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hall) q hmem

private theorem isPrime_341861_sound {p : ℕ} (hp : p ≤ 5449) (h : isPrime_341861 p = true) :
    p.Prime := by
  simp only [isPrime_341861, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_le : p.minFac ≤ 74 := by nlinarith
  have hm_mem := smallPrimes_341861_complete hm_le hm_prime
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod


private def wits341861 : List (ℕ × ℕ) :=
  [ (3, 1), (5, 1), (7, 2), (11, 1), (13, 2), (17, 3), (19, 5), (23, 1), (29, 1), (31, 5), (37, 2), (41, 1), (43, 2), (47, 3), (53, 1), (59, 6), (61, 3), (67, 2), (71, 4), (73, 2), (79, 2), (83, 1), (89, 1), (97, 2), (101, 3), (103, 3), (107, 3), (109, 5), (113, 1), (127, 2), (131, 1), (137, 3), (139, 2), (149, 4), (151, 3), (157, 5), (163, 2), (167, 7), (173, 1), (179, 1), (181, 3), (191, 1), (193, 2), (197, 9), (199, 2), (211, 5), (223, 6), (227, 12), (229, 6), (233, 1), (239, 1), (241, 3), (251, 1), (257, 3), (263, 3), (269, 4), (271, 3), (277, 2), (281, 1), (283, 3), (293, 1) ]

private def ok341861 (w : ℕ × ℕ) : Bool :=
  let (p, k) := w
  1 ≤ k && 2 * k * p + 1 < p ^ 2 && 2 * k * p + 1 ≤ 5449 && isPrime_341861 (2 * k * p + 1)

private theorem wits_fst :
    wits341861.map Prod.fst = (List.range' 3 298).filter isPrime_341861 := by
  set_option maxRecDepth 4096 in
  decide

private theorem isPrime_341861_of_prime {p : ℕ} (hp : p.Prime) :
    isPrime_341861 p = true := by
  simp only [isPrime_341861, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases hgt : p < d * d
  · left; exact hgt
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have hdd : d * d ≤ p := Nat.le_of_not_lt hgt
    have hp2 : 2 ≤ p := hp.two_le
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · have : ∀ x ∈ smallPrimes_341861, 2 ≤ x := by decide
      have := this 1 hd
      omega
    · nlinarith

private theorem wits_ok : wits341861.all ok341861 = true := by
  set_option maxRecDepth 4096 in
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a341861_R1.H1 := by
  intro p hp300 hp hp3
  have hm : p ∈ (List.range' 3 298).filter isPrime_341861 := by
    rw [List.mem_filter, List.mem_range']
    exact ⟨⟨p - 3, by omega, by omega⟩, isPrime_341861_of_prime hp⟩
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨p', k⟩, ht, hEq⟩ := hm
  dsimp at hEq
  rcases hEq with rfl
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [ok341861, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hk1, hlt⟩, hbd⟩, hq_ok⟩
  exact ⟨k, hk1, isPrime_341861_sound (by omega) hq_ok, hlt⟩
