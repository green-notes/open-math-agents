import OMAReductions.R_oeis_a079629_R1

private def smallPrimes_079629 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]

private def isPrime_079629 (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes_079629.all (fun d => d * d > p || p % d != 0)

private theorem isPrime200_079629_iff {p : ℕ} (hp : p ≤ 282) :
    (2 ≤ p && (List.range' 2 281).all (fun d => d * d > p || p % d != 0)) = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    by_contra hnp
    have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hm_dvd := Nat.minFac_dvd p
    have hm_sq : p.minFac * p.minFac ≤ p := by
      simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
    have hm_lt : p.minFac < 283 := by nlinarith
    have hm_mem : p.minFac ∈ List.range' 2 281 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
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

private theorem smallPrimes_079629_complete {q : ℕ} (hq_le : q ≤ 282) (hq : q.Prime) :
    q ∈ smallPrimes_079629 := by
  have hall : ((List.range 283).filter (fun p => 2 ≤ p && (List.range' 2 281).all (fun d => d * d > p || p % d != 0))).all (fun d => d ∈ smallPrimes_079629) = true := by
    set_option maxRecDepth 4096 in
    decide
  have hmem : q ∈ (List.range 283).filter (fun p => 2 ≤ p && (List.range' 2 281).all (fun d => d * d > p || p % d != 0)) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, (isPrime200_079629_iff hq_le).mpr hq⟩
  simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hall) q hmem

private theorem isPrime_079629_sound {p : ℕ} (hp : p ≤ 78979) (h : isPrime_079629 p = true) :
    p.Prime := by
  simp only [isPrime_079629, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_le : p.minFac ≤ 282 := by nlinarith
  have hm_mem := smallPrimes_079629_complete hm_le hm_prime
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod


private def wits079629 : List (ℕ × ℕ) :=
  [ (3, 11), (5, 29), (11, 137), (17, 311), (29, 857), (41, 1697), (59, 3527), (71, 5099), (101, 10271), (107, 11489), (137, 18911), (149, 22271), (179, 32057), (191, 36527), (197, 38921), (227, 51719), (239, 57191), (269, 72467), (281, 78977) ]

private def ok079629 (w : ℕ × ℕ) : Bool :=
  let (p, r) := w
  p ^ 2 < r && r + 2 < (p + 2) ^ 2 && r + 2 ≤ 78979 && isPrime_079629 r && isPrime_079629 (r + 2)

private theorem wits_fst :
    wits079629.map Prod.fst =
      (List.range 301).filter (fun p => isPrime_079629 p && isPrime_079629 (p + 2)) := by
  set_option maxRecDepth 4096 in
  decide

private theorem isPrime_079629_of_prime {p : ℕ} (hp_le : p ≤ 78979) (hp : p.Prime) :
    isPrime_079629 p = true := by
  simp only [isPrime_079629, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases hgt : p < d * d
  · left; exact hgt
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have hdd : d * d ≤ p := Nat.le_of_not_lt hgt
    have hp2 : 2 ≤ p := hp.two_le
    have hd_ge2 : 2 ≤ d := by
      have : ∀ x ∈ smallPrimes_079629, 2 ≤ x := by decide
      exact this d hd
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · have hd_le : d ≤ 282 := by
        have : ∀ x ∈ smallPrimes_079629, x ≤ 282 := by decide
        exact this d hd
      nlinarith

private theorem wits_ok : wits079629.all ok079629 = true := by
  set_option maxRecDepth 4096 in
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a079629_R1.H1 := by
  intro p hp300 hp1 hp2
  have hm : p ∈ (List.range 301).filter (fun p => isPrime_079629 p && isPrime_079629 (p + 2)) := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    simp [isPrime_079629_of_prime (by omega) hp1, isPrime_079629_of_prime (by omega) hp2]
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨p', r⟩, ht, hEq⟩ := hm
  dsimp at hEq
  rcases hEq with rfl
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [ok079629, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hlt1, hlt2⟩, hr_le⟩, hr1⟩, hr2⟩
  exact ⟨r, isPrime_079629_sound (by omega) hr1, isPrime_079629_sound hr_le hr2, hlt1, hlt2⟩
