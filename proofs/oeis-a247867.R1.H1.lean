import OMAReductions.R_oeis_a247867_R1

private def smallPrimes_247867 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def isPrime_247867 (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes_247867.all (fun d => d * d > p || p % d != 0)

private theorem isPrime200_247867_iff {p : ℕ} (hp : p ≤ 162) :
    (2 ≤ p && (List.range' 2 161).all (fun d => d * d > p || p % d != 0)) = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    by_contra hnp
    have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hm_dvd := Nat.minFac_dvd p
    have hm_sq : p.minFac * p.minFac ≤ p := by
      simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
    have hm_lt : p.minFac < 163 := by nlinarith
    have hm_mem : p.minFac ∈ List.range' 2 161 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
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

private theorem smallPrimes_247867_complete {q : ℕ} (hq_le : q ≤ 162) (hq : q.Prime) :
    q ∈ smallPrimes_247867 := by
  have hall : ((List.range 163).filter (fun p => 2 ≤ p && (List.range' 2 161).all (fun d => d * d > p || p % d != 0))).all (fun d => d ∈ smallPrimes_247867) = true := by
    set_option maxRecDepth 4096 in
    decide
  have hmem : q ∈ (List.range 163).filter (fun p => 2 ≤ p && (List.range' 2 161).all (fun d => d * d > p || p % d != 0)) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, (isPrime200_247867_iff hq_le).mpr hq⟩
  simpa only [decide_eq_true_eq] using (List.all_eq_true.mp hall) q hmem

private theorem isPrime_247867_sound {p : ℕ} (hp : p ≤ 26153) (h : isPrime_247867 p = true) :
    p.Prime := by
  simp only [isPrime_247867, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_le : p.minFac ≤ 162 := by nlinarith
  have hm_mem := smallPrimes_247867_complete hm_le hm_prime
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod


private def wits247867 : List (ℕ × ℕ) :=
  [ (5, 13), (11, 37), (17, 71), (29, 157), (41, 263), (59, 457), (71, 599), (101, 1019), (107, 1109), (137, 1607), (149, 1823), (179, 2399), (191, 2647), (197, 2767), (227, 3433), (239, 3697), (269, 4421), (281, 4721), (311, 5501), (347, 6469), (419, 8581), (431, 8951), (461, 9901), (521, 11897), (569, 13577), (599, 14669), (617, 15329), (641, 16229), (659, 16921), (809, 23011), (821, 23531), (827, 23789), (857, 25097), (881, 26153) ]

private def ok247867 (w : ℕ × ℕ) : Bool :=
  let (k, p) := w
  k ^ 3 ≤ p ^ 2 && p ^ 2 ≤ k ^ 2 * (k + 2) && p ≤ 26153 && isPrime_247867 p

private theorem wits_fst :
    wits247867.map Prod.fst =
      (List.range' 5 996).filter (fun k => isPrime_247867 k && isPrime_247867 (k + 2)) := by
  set_option maxRecDepth 4096 in
  decide

private theorem isPrime_247867_of_prime {p : ℕ} (hp : p.Prime) :
    isPrime_247867 p = true := by
  simp only [isPrime_247867, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases hgt : p < d * d
  · left; exact hgt
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have hdd : d * d ≤ p := Nat.le_of_not_lt hgt
    have hp2 : 2 ≤ p := hp.two_le
    have hd_ge2 : 2 ≤ d := by
      have : ∀ x ∈ smallPrimes_247867, 2 ≤ x := by decide
      exact this d hd
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · nlinarith

private theorem wits_ok : wits247867.all ok247867 = true := by
  set_option maxRecDepth 4096 in
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a247867_R1.H1 := by
  intro k hk1000 hk1 hk2 hk5
  have hm : k ∈ (List.range' 5 996).filter (fun k => isPrime_247867 k && isPrime_247867 (k + 2)) := by
    rw [List.mem_filter, List.mem_range']
    refine ⟨⟨k - 5, by omega, by omega⟩, ?_⟩
    simp [isPrime_247867_of_prime hk1, isPrime_247867_of_prime hk2]
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨k', p⟩, ht, hEq⟩ := hm
  dsimp at hEq
  rcases hEq with rfl
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [ok247867, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hle1, hle2⟩, hp_le⟩, hp_ok⟩
  exact ⟨p, isPrime_247867_sound (by omega) hp_ok, hle1, hle2⟩
