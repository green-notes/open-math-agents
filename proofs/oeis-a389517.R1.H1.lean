import OMAReductions.R_oeis_a389517_R1

-- Step oeis-a389517.R1.H1: hypothesis H1 of reduction oeis-a389517.R1
-- Credit: @edward

open OMA.S_oeis_a389517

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
      intro heq
      rw [heq] at hnp
      exact hnp hmf_prime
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

private def countSpan2 : ℕ → ℕ → ℕ
  | 0, lo => if isPrime83 lo then 1 else 0
  | d + 1, lo => countSpan2 d lo + countSpan2 d (lo + 2 ^ d)

private lemma countSpan2_eq (d lo : ℕ) (h : lo + 2 ^ d ≤ 7921) :
    Nat.count Nat.Prime (lo + 2 ^ d) = Nat.count Nat.Prime lo + countSpan2 d lo := by
  classical
  induction d generalizing lo with
  | zero =>
    simp only [pow_zero, countSpan2]
    rw [Nat.count_succ]
    have hiff := (isPrime83_iff (by omega : lo < 7921))
    by_cases hp : Nat.Prime lo
    · have ht : isPrime83 lo = true := hiff.mpr hp
      rw [if_pos hp, if_pos ht]
    · have hf : isPrime83 lo ≠ true := fun h1 => hp (hiff.mp h1)
      rw [if_neg hp, if_neg hf, add_zero]
  | succ d ih =>
    have hpow : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by ring
    have hle1 : lo + 2 ^ d ≤ 7921 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right (2 ^ d) (2 ^ d)) lo) (by rw [← add_assoc, ← hpow]; exact h)
    rw [hpow, ih (lo + 2 ^ d) (by rw [← hpow]; exact h), ih lo hle1, countSpan2, add_assoc]

private def Target (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
    2 * n = prime (a ^ 2) + prime (b ^ 2) + prime (c ^ 2) + prime (d ^ 2)

private lemma mk_wit {n a b c d va vb vc vd : ℕ}
    (ha : 1 ≤ a ∧ prime (a ^ 2) = va)
    (hb : 1 ≤ b ∧ prime (b ^ 2) = vb)
    (hc : 1 ≤ c ∧ prime (c ^ 2) = vc)
    (hd : 1 ≤ d ∧ prime (d ^ 2) = vd)
    (hsum : 2 * n = va + vb + vc + vd) : Target n :=
  ⟨a, b, c, d, ha.1, hb.1, hc.1, hd.1, by rw [ha.2, hb.2, hc.2, hd.2, hsum]⟩

private lemma c0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
private lemma c1 : Nat.count Nat.Prime 64 = 18 := by rw [show 64 = 0 + 2 ^ 6 from rfl, countSpan2_eq 6 0 (by omega), c0, show countSpan2 6 0 = 18 from rfl]
private lemma c2 : Nat.count Nat.Prime 128 = 31 := by rw [show 128 = 64 + 2 ^ 6 from rfl, countSpan2_eq 6 64 (by omega), c1, show countSpan2 6 64 = 13 from rfl]
private lemma c3 : Nat.count Nat.Prime 192 = 43 := by rw [show 192 = 128 + 2 ^ 6 from rfl, countSpan2_eq 6 128 (by omega), c2, show countSpan2 6 128 = 12 from rfl]
private lemma c4 : Nat.count Nat.Prime 256 = 54 := by rw [show 256 = 192 + 2 ^ 6 from rfl, countSpan2_eq 6 192 (by omega), c3, show countSpan2 6 192 = 11 from rfl]
private lemma c5 : Nat.count Nat.Prime 320 = 66 := by rw [show 320 = 256 + 2 ^ 6 from rfl, countSpan2_eq 6 256 (by omega), c4, show countSpan2 6 256 = 12 from rfl]
private lemma c6 : Nat.count Nat.Prime 384 = 76 := by rw [show 384 = 320 + 2 ^ 6 from rfl, countSpan2_eq 6 320 (by omega), c5, show countSpan2 6 320 = 10 from rfl]
private lemma c7 : Nat.count Nat.Prime 448 = 86 := by rw [show 448 = 384 + 2 ^ 6 from rfl, countSpan2_eq 6 384 (by omega), c6, show countSpan2 6 384 = 10 from rfl]
private lemma c8 : Nat.count Nat.Prime 512 = 97 := by rw [show 512 = 448 + 2 ^ 6 from rfl, countSpan2_eq 6 448 (by omega), c7, show countSpan2 6 448 = 11 from rfl]
private lemma c9 : Nat.count Nat.Prime 576 = 105 := by rw [show 576 = 512 + 2 ^ 6 from rfl, countSpan2_eq 6 512 (by omega), c8, show countSpan2 6 512 = 8 from rfl]
private lemma c10 : Nat.count Nat.Prime 640 = 115 := by rw [show 640 = 576 + 2 ^ 6 from rfl, countSpan2_eq 6 576 (by omega), c9, show countSpan2 6 576 = 10 from rfl]
private lemma c11 : Nat.count Nat.Prime 704 = 126 := by rw [show 704 = 640 + 2 ^ 6 from rfl, countSpan2_eq 6 640 (by omega), c10, show countSpan2 6 640 = 11 from rfl]
private lemma c12 : Nat.count Nat.Prime 768 = 135 := by rw [show 768 = 704 + 2 ^ 6 from rfl, countSpan2_eq 6 704 (by omega), c11, show countSpan2 6 704 = 9 from rfl]
private lemma c13 : Nat.count Nat.Prime 832 = 145 := by rw [show 832 = 768 + 2 ^ 6 from rfl, countSpan2_eq 6 768 (by omega), c12, show countSpan2 6 768 = 10 from rfl]
private lemma c14 : Nat.count Nat.Prime 896 = 154 := by rw [show 896 = 832 + 2 ^ 6 from rfl, countSpan2_eq 6 832 (by omega), c13, show countSpan2 6 832 = 9 from rfl]
private lemma c15 : Nat.count Nat.Prime 960 = 162 := by rw [show 960 = 896 + 2 ^ 6 from rfl, countSpan2_eq 6 896 (by omega), c14, show countSpan2 6 896 = 8 from rfl]
private lemma c16 : Nat.count Nat.Prime 1024 = 172 := by rw [show 1024 = 960 + 2 ^ 6 from rfl, countSpan2_eq 6 960 (by omega), c15, show countSpan2 6 960 = 10 from rfl]
private lemma c17 : Nat.count Nat.Prime 1088 = 181 := by rw [show 1088 = 1024 + 2 ^ 6 from rfl, countSpan2_eq 6 1024 (by omega), c16, show countSpan2 6 1024 = 9 from rfl]
private lemma c18 : Nat.count Nat.Prime 1152 = 190 := by rw [show 1152 = 1088 + 2 ^ 6 from rfl, countSpan2_eq 6 1088 (by omega), c17, show countSpan2 6 1088 = 9 from rfl]
private lemma c19 : Nat.count Nat.Prime 1216 = 198 := by rw [show 1216 = 1152 + 2 ^ 6 from rfl, countSpan2_eq 6 1152 (by omega), c18, show countSpan2 6 1152 = 8 from rfl]
private lemma c20 : Nat.count Nat.Prime 1280 = 207 := by rw [show 1280 = 1216 + 2 ^ 6 from rfl, countSpan2_eq 6 1216 (by omega), c19, show countSpan2 6 1216 = 9 from rfl]
private lemma c21 : Nat.count Nat.Prime 1344 = 217 := by rw [show 1344 = 1280 + 2 ^ 6 from rfl, countSpan2_eq 6 1280 (by omega), c20, show countSpan2 6 1280 = 10 from rfl]
private lemma c22 : Nat.count Nat.Prime 1408 = 222 := by rw [show 1408 = 1344 + 2 ^ 6 from rfl, countSpan2_eq 6 1344 (by omega), c21, show countSpan2 6 1344 = 5 from rfl]
private lemma c23 : Nat.count Nat.Prime 1472 = 233 := by rw [show 1472 = 1408 + 2 ^ 6 from rfl, countSpan2_eq 6 1408 (by omega), c22, show countSpan2 6 1408 = 11 from rfl]
private lemma c24 : Nat.count Nat.Prime 1536 = 242 := by rw [show 1536 = 1472 + 2 ^ 6 from rfl, countSpan2_eq 6 1472 (by omega), c23, show countSpan2 6 1472 = 9 from rfl]
private lemma c25 : Nat.count Nat.Prime 1600 = 251 := by rw [show 1600 = 1536 + 2 ^ 6 from rfl, countSpan2_eq 6 1536 (by omega), c24, show countSpan2 6 1536 = 9 from rfl]
private lemma c26 : Nat.count Nat.Prime 1664 = 261 := by rw [show 1664 = 1600 + 2 ^ 6 from rfl, countSpan2_eq 6 1600 (by omega), c25, show countSpan2 6 1600 = 10 from rfl]
private lemma c27 : Nat.count Nat.Prime 1728 = 269 := by rw [show 1728 = 1664 + 2 ^ 6 from rfl, countSpan2_eq 6 1664 (by omega), c26, show countSpan2 6 1664 = 8 from rfl]
private lemma c28 : Nat.count Nat.Prime 1792 = 278 := by rw [show 1792 = 1728 + 2 ^ 6 from rfl, countSpan2_eq 6 1728 (by omega), c27, show countSpan2 6 1728 = 9 from rfl]
private lemma c29 : Nat.count Nat.Prime 1856 = 283 := by rw [show 1856 = 1792 + 2 ^ 6 from rfl, countSpan2_eq 6 1792 (by omega), c28, show countSpan2 6 1792 = 5 from rfl]
private lemma c30 : Nat.count Nat.Prime 1920 = 293 := by rw [show 1920 = 1856 + 2 ^ 6 from rfl, countSpan2_eq 6 1856 (by omega), c29, show countSpan2 6 1856 = 10 from rfl]
private lemma c31 : Nat.count Nat.Prime 1984 = 299 := by rw [show 1984 = 1920 + 2 ^ 6 from rfl, countSpan2_eq 6 1920 (by omega), c30, show countSpan2 6 1920 = 6 from rfl]
private lemma c32 : Nat.count Nat.Prime 2048 = 309 := by rw [show 2048 = 1984 + 2 ^ 6 from rfl, countSpan2_eq 6 1984 (by omega), c31, show countSpan2 6 1984 = 10 from rfl]
private lemma c33 : Nat.count Nat.Prime 2112 = 318 := by rw [show 2112 = 2048 + 2 ^ 6 from rfl, countSpan2_eq 6 2048 (by omega), c32, show countSpan2 6 2048 = 9 from rfl]
private lemma c34 : Nat.count Nat.Prime 2176 = 326 := by rw [show 2176 = 2112 + 2 ^ 6 from rfl, countSpan2_eq 6 2112 (by omega), c33, show countSpan2 6 2112 = 8 from rfl]
private lemma c35 : Nat.count Nat.Prime 2240 = 333 := by rw [show 2240 = 2176 + 2 ^ 6 from rfl, countSpan2_eq 6 2176 (by omega), c34, show countSpan2 6 2176 = 7 from rfl]
private lemma c36 : Nat.count Nat.Prime 2304 = 342 := by rw [show 2304 = 2240 + 2 ^ 6 from rfl, countSpan2_eq 6 2240 (by omega), c35, show countSpan2 6 2240 = 9 from rfl]
private lemma c37 : Nat.count Nat.Prime 2368 = 350 := by rw [show 2368 = 2304 + 2 ^ 6 from rfl, countSpan2_eq 6 2304 (by omega), c36, show countSpan2 6 2304 = 8 from rfl]
private lemma c38 : Nat.count Nat.Prime 2432 = 360 := by rw [show 2432 = 2368 + 2 ^ 6 from rfl, countSpan2_eq 6 2368 (by omega), c37, show countSpan2 6 2368 = 10 from rfl]
private lemma c39 : Nat.count Nat.Prime 2496 = 367 := by rw [show 2496 = 2432 + 2 ^ 6 from rfl, countSpan2_eq 6 2432 (by omega), c38, show countSpan2 6 2432 = 7 from rfl]
private lemma c40 : Nat.count Nat.Prime 2560 = 375 := by rw [show 2560 = 2496 + 2 ^ 6 from rfl, countSpan2_eq 6 2496 (by omega), c39, show countSpan2 6 2496 = 8 from rfl]
private lemma c41 : Nat.count Nat.Prime 2624 = 381 := by rw [show 2624 = 2560 + 2 ^ 6 from rfl, countSpan2_eq 6 2560 (by omega), c40, show countSpan2 6 2560 = 6 from rfl]
private lemma c42 : Nat.count Nat.Prime 2688 = 390 := by rw [show 2688 = 2624 + 2 ^ 6 from rfl, countSpan2_eq 6 2624 (by omega), c41, show countSpan2 6 2624 = 9 from rfl]
private lemma c43 : Nat.count Nat.Prime 2752 = 401 := by rw [show 2752 = 2688 + 2 ^ 6 from rfl, countSpan2_eq 6 2688 (by omega), c42, show countSpan2 6 2688 = 11 from rfl]
private lemma c44 : Nat.count Nat.Prime 2816 = 409 := by rw [show 2816 = 2752 + 2 ^ 6 from rfl, countSpan2_eq 6 2752 (by omega), c43, show countSpan2 6 2752 = 8 from rfl]
private lemma c45 : Nat.count Nat.Prime 2880 = 417 := by rw [show 2880 = 2816 + 2 ^ 6 from rfl, countSpan2_eq 6 2816 (by omega), c44, show countSpan2 6 2816 = 8 from rfl]
private lemma c46 : Nat.count Nat.Prime 2944 = 424 := by rw [show 2944 = 2880 + 2 ^ 6 from rfl, countSpan2_eq 6 2880 (by omega), c45, show countSpan2 6 2880 = 7 from rfl]
private lemma c47 : Nat.count Nat.Prime 3008 = 431 := by rw [show 3008 = 2944 + 2 ^ 6 from rfl, countSpan2_eq 6 2944 (by omega), c46, show countSpan2 6 2944 = 7 from rfl]
private lemma c48 : Nat.count Nat.Prime 3072 = 439 := by rw [show 3072 = 3008 + 2 ^ 6 from rfl, countSpan2_eq 6 3008 (by omega), c47, show countSpan2 6 3008 = 8 from rfl]
private lemma c49 : Nat.count Nat.Prime 3136 = 445 := by rw [show 3136 = 3072 + 2 ^ 6 from rfl, countSpan2_eq 6 3072 (by omega), c48, show countSpan2 6 3072 = 6 from rfl]
private lemma c50 : Nat.count Nat.Prime 3200 = 452 := by rw [show 3200 = 3136 + 2 ^ 6 from rfl, countSpan2_eq 6 3136 (by omega), c49, show countSpan2 6 3136 = 7 from rfl]
private lemma c51 : Nat.count Nat.Prime 3264 = 461 := by rw [show 3264 = 3200 + 2 ^ 6 from rfl, countSpan2_eq 6 3200 (by omega), c50, show countSpan2 6 3200 = 9 from rfl]
private lemma c52 : Nat.count Nat.Prime 3328 = 468 := by rw [show 3328 = 3264 + 2 ^ 6 from rfl, countSpan2_eq 6 3264 (by omega), c51, show countSpan2 6 3264 = 7 from rfl]
private lemma c53 : Nat.count Nat.Prime 3392 = 478 := by rw [show 3392 = 3328 + 2 ^ 6 from rfl, countSpan2_eq 6 3328 (by omega), c52, show countSpan2 6 3328 = 10 from rfl]
private lemma c54 : Nat.count Nat.Prime 3456 = 482 := by rw [show 3456 = 3392 + 2 ^ 6 from rfl, countSpan2_eq 6 3392 (by omega), c53, show countSpan2 6 3392 = 4 from rfl]
private lemma c55 : Nat.count Nat.Prime 3520 = 491 := by rw [show 3520 = 3456 + 2 ^ 6 from rfl, countSpan2_eq 6 3456 (by omega), c54, show countSpan2 6 3456 = 9 from rfl]
private lemma c56 : Nat.count Nat.Prime 3584 = 502 := by rw [show 3584 = 3520 + 2 ^ 6 from rfl, countSpan2_eq 6 3520 (by omega), c55, show countSpan2 6 3520 = 11 from rfl]
private lemma c57 : Nat.count Nat.Prime 3648 = 510 := by rw [show 3648 = 3584 + 2 ^ 6 from rfl, countSpan2_eq 6 3584 (by omega), c56, show countSpan2 6 3584 = 8 from rfl]
private lemma c58 : Nat.count Nat.Prime 3712 = 518 := by rw [show 3712 = 3648 + 2 ^ 6 from rfl, countSpan2_eq 6 3648 (by omega), c57, show countSpan2 6 3648 = 8 from rfl]
private lemma c59 : Nat.count Nat.Prime 3776 = 525 := by rw [show 3776 = 3712 + 2 ^ 6 from rfl, countSpan2_eq 6 3712 (by omega), c58, show countSpan2 6 3712 = 7 from rfl]
private lemma c60 : Nat.count Nat.Prime 3840 = 532 := by rw [show 3840 = 3776 + 2 ^ 6 from rfl, countSpan2_eq 6 3776 (by omega), c59, show countSpan2 6 3776 = 7 from rfl]
private lemma c61 : Nat.count Nat.Prime 3904 = 539 := by rw [show 3904 = 3840 + 2 ^ 6 from rfl, countSpan2_eq 6 3840 (by omega), c60, show countSpan2 6 3840 = 7 from rfl]
private lemma c62 : Nat.count Nat.Prime 3968 = 549 := by rw [show 3968 = 3904 + 2 ^ 6 from rfl, countSpan2_eq 6 3904 (by omega), c61, show countSpan2 6 3904 = 10 from rfl]
private lemma c63 : Nat.count Nat.Prime 4032 = 557 := by rw [show 4032 = 3968 + 2 ^ 6 from rfl, countSpan2_eq 6 3968 (by omega), c62, show countSpan2 6 3968 = 8 from rfl]
private lemma c64 : Nat.count Nat.Prime 4096 = 564 := by rw [show 4096 = 4032 + 2 ^ 6 from rfl, countSpan2_eq 6 4032 (by omega), c63, show countSpan2 6 4032 = 7 from rfl]
private lemma c65 : Nat.count Nat.Prime 4160 = 573 := by rw [show 4160 = 4096 + 2 ^ 6 from rfl, countSpan2_eq 6 4096 (by omega), c64, show countSpan2 6 4096 = 9 from rfl]
private lemma c66 : Nat.count Nat.Prime 4224 = 578 := by rw [show 4224 = 4160 + 2 ^ 6 from rfl, countSpan2_eq 6 4160 (by omega), c65, show countSpan2 6 4160 = 5 from rfl]
private lemma c67 : Nat.count Nat.Prime 4288 = 588 := by rw [show 4288 = 4224 + 2 ^ 6 from rfl, countSpan2_eq 6 4224 (by omega), c66, show countSpan2 6 4224 = 10 from rfl]
private lemma c68 : Nat.count Nat.Prime 4352 = 594 := by rw [show 4352 = 4288 + 2 ^ 6 from rfl, countSpan2_eq 6 4288 (by omega), c67, show countSpan2 6 4288 = 6 from rfl]
private lemma c69 : Nat.count Nat.Prime 4416 = 600 := by rw [show 4416 = 4352 + 2 ^ 6 from rfl, countSpan2_eq 6 4352 (by omega), c68, show countSpan2 6 4352 = 6 from rfl]
private lemma c70 : Nat.count Nat.Prime 4480 = 607 := by rw [show 4480 = 4416 + 2 ^ 6 from rfl, countSpan2_eq 6 4416 (by omega), c69, show countSpan2 6 4416 = 7 from rfl]
private lemma c71 : Nat.count Nat.Prime 4544 = 615 := by rw [show 4544 = 4480 + 2 ^ 6 from rfl, countSpan2_eq 6 4480 (by omega), c70, show countSpan2 6 4480 = 8 from rfl]
private lemma c72 : Nat.count Nat.Prime 4608 = 623 := by rw [show 4608 = 4544 + 2 ^ 6 from rfl, countSpan2_eq 6 4544 (by omega), c71, show countSpan2 6 4544 = 8 from rfl]
private lemma c73 : Nat.count Nat.Prime 4672 = 631 := by rw [show 4672 = 4608 + 2 ^ 6 from rfl, countSpan2_eq 6 4608 (by omega), c72, show countSpan2 6 4608 = 8 from rfl]
private lemma c74 : Nat.count Nat.Prime 4736 = 639 := by rw [show 4736 = 4672 + 2 ^ 6 from rfl, countSpan2_eq 6 4672 (by omega), c73, show countSpan2 6 4672 = 8 from rfl]
private lemma c75 : Nat.count Nat.Prime 4800 = 646 := by rw [show 4800 = 4736 + 2 ^ 6 from rfl, countSpan2_eq 6 4736 (by omega), c74, show countSpan2 6 4736 = 7 from rfl]
private lemma c76 : Nat.count Nat.Prime 4864 = 651 := by rw [show 4864 = 4800 + 2 ^ 6 from rfl, countSpan2_eq 6 4800 (by omega), c75, show countSpan2 6 4800 = 5 from rfl]
private lemma c77 : Nat.count Nat.Prime 4928 = 657 := by rw [show 4928 = 4864 + 2 ^ 6 from rfl, countSpan2_eq 6 4864 (by omega), c76, show countSpan2 6 4864 = 6 from rfl]
private lemma c78 : Nat.count Nat.Prime 4992 = 667 := by rw [show 4992 = 4928 + 2 ^ 6 from rfl, countSpan2_eq 6 4928 (by omega), c77, show countSpan2 6 4928 = 10 from rfl]
private lemma c79 : Nat.count Nat.Prime 5056 = 676 := by rw [show 5056 = 4992 + 2 ^ 6 from rfl, countSpan2_eq 6 4992 (by omega), c78, show countSpan2 6 4992 = 9 from rfl]
private lemma c80 : Nat.count Nat.Prime 5120 = 685 := by rw [show 5120 = 5056 + 2 ^ 6 from rfl, countSpan2_eq 6 5056 (by omega), c79, show countSpan2 6 5056 = 9 from rfl]
private lemma c81 : Nat.count Nat.Prime 5184 = 690 := by rw [show 5184 = 5120 + 2 ^ 6 from rfl, countSpan2_eq 6 5120 (by omega), c80, show countSpan2 6 5120 = 5 from rfl]
private lemma c82 : Nat.count Nat.Prime 5248 = 697 := by rw [show 5248 = 5184 + 2 ^ 6 from rfl, countSpan2_eq 6 5184 (by omega), c81, show countSpan2 6 5184 = 7 from rfl]
private lemma c83 : Nat.count Nat.Prime 5312 = 704 := by rw [show 5312 = 5248 + 2 ^ 6 from rfl, countSpan2_eq 6 5248 (by omega), c82, show countSpan2 6 5248 = 7 from rfl]
private lemma c84 : Nat.count Nat.Prime 5376 = 708 := by rw [show 5376 = 5312 + 2 ^ 6 from rfl, countSpan2_eq 6 5312 (by omega), c83, show countSpan2 6 5312 = 4 from rfl]
private lemma c85 : Nat.count Nat.Prime 5440 = 718 := by rw [show 5440 = 5376 + 2 ^ 6 from rfl, countSpan2_eq 6 5376 (by omega), c84, show countSpan2 6 5376 = 10 from rfl]
private lemma c86 : Nat.count Nat.Prime 5504 = 727 := by rw [show 5504 = 5440 + 2 ^ 6 from rfl, countSpan2_eq 6 5440 (by omega), c85, show countSpan2 6 5440 = 9 from rfl]
private lemma c87 : Nat.count Nat.Prime 5568 = 734 := by rw [show 5568 = 5504 + 2 ^ 6 from rfl, countSpan2_eq 6 5504 (by omega), c86, show countSpan2 6 5504 = 7 from rfl]
private lemma c88 : Nat.count Nat.Prime 5632 = 739 := by rw [show 5632 = 5568 + 2 ^ 6 from rfl, countSpan2_eq 6 5568 (by omega), c87, show countSpan2 6 5568 = 5 from rfl]
private lemma c89 : Nat.count Nat.Prime 5696 = 750 := by rw [show 5696 = 5632 + 2 ^ 6 from rfl, countSpan2_eq 6 5632 (by omega), c88, show countSpan2 6 5632 = 11 from rfl]
private lemma c90 : Nat.count Nat.Prime 5760 = 757 := by rw [show 5760 = 5696 + 2 ^ 6 from rfl, countSpan2_eq 6 5696 (by omega), c89, show countSpan2 6 5696 = 7 from rfl]
private lemma c91 : Nat.count Nat.Prime 5824 = 764 := by rw [show 5824 = 5760 + 2 ^ 6 from rfl, countSpan2_eq 6 5760 (by omega), c90, show countSpan2 6 5760 = 7 from rfl]
private lemma c92 : Nat.count Nat.Prime 5888 = 775 := by rw [show 5888 = 5824 + 2 ^ 6 from rfl, countSpan2_eq 6 5824 (by omega), c91, show countSpan2 6 5824 = 11 from rfl]
private lemma c93 : Nat.count Nat.Prime 5952 = 780 := by rw [show 5952 = 5888 + 2 ^ 6 from rfl, countSpan2_eq 6 5888 (by omega), c92, show countSpan2 6 5888 = 5 from rfl]
private lemma c94 : Nat.count Nat.Prime 6016 = 785 := by rw [show 6016 = 5952 + 2 ^ 6 from rfl, countSpan2_eq 6 5952 (by omega), c93, show countSpan2 6 5952 = 5 from rfl]
private lemma c95 : Nat.count Nat.Prime 6080 = 793 := by rw [show 6080 = 6016 + 2 ^ 6 from rfl, countSpan2_eq 6 6016 (by omega), c94, show countSpan2 6 6016 = 8 from rfl]
private lemma c96 : Nat.count Nat.Prime 6144 = 801 := by rw [show 6144 = 6080 + 2 ^ 6 from rfl, countSpan2_eq 6 6080 (by omega), c95, show countSpan2 6 6080 = 8 from rfl]
private lemma c97 : Nat.count Nat.Prime 6208 = 807 := by rw [show 6208 = 6144 + 2 ^ 6 from rfl, countSpan2_eq 6 6144 (by omega), c96, show countSpan2 6 6144 = 6 from rfl]
private lemma c98 : Nat.count Nat.Prime 6272 = 816 := by rw [show 6272 = 6208 + 2 ^ 6 from rfl, countSpan2_eq 6 6208 (by omega), c97, show countSpan2 6 6208 = 9 from rfl]
private lemma c99 : Nat.count Nat.Prime 6336 = 824 := by rw [show 6336 = 6272 + 2 ^ 6 from rfl, countSpan2_eq 6 6272 (by omega), c98, show countSpan2 6 6272 = 8 from rfl]
private lemma c100 : Nat.count Nat.Prime 6400 = 834 := by rw [show 6400 = 6336 + 2 ^ 6 from rfl, countSpan2_eq 6 6336 (by omega), c99, show countSpan2 6 6336 = 10 from rfl]
private lemma c101 : Nat.count Nat.Prime 6464 = 838 := by rw [show 6464 = 6400 + 2 ^ 6 from rfl, countSpan2_eq 6 6400 (by omega), c100, show countSpan2 6 6400 = 4 from rfl]
private lemma c102 : Nat.count Nat.Prime 6528 = 843 := by rw [show 6528 = 6464 + 2 ^ 6 from rfl, countSpan2_eq 6 6464 (by omega), c101, show countSpan2 6 6464 = 5 from rfl]
private lemma c103 : Nat.count Nat.Prime 6592 = 852 := by rw [show 6592 = 6528 + 2 ^ 6 from rfl, countSpan2_eq 6 6528 (by omega), c102, show countSpan2 6 6528 = 9 from rfl]
private lemma c104 : Nat.count Nat.Prime 6656 = 857 := by rw [show 6656 = 6592 + 2 ^ 6 from rfl, countSpan2_eq 6 6592 (by omega), c103, show countSpan2 6 6592 = 5 from rfl]
private lemma c105 : Nat.count Nat.Prime 6720 = 867 := by rw [show 6720 = 6656 + 2 ^ 6 from rfl, countSpan2_eq 6 6656 (by omega), c104, show countSpan2 6 6656 = 10 from rfl]
private lemma c106 : Nat.count Nat.Prime 6784 = 873 := by rw [show 6784 = 6720 + 2 ^ 6 from rfl, countSpan2_eq 6 6720 (by omega), c105, show countSpan2 6 6720 = 6 from rfl]
private lemma c107 : Nat.count Nat.Prime 6848 = 881 := by rw [show 6848 = 6784 + 2 ^ 6 from rfl, countSpan2_eq 6 6784 (by omega), c106, show countSpan2 6 6784 = 8 from rfl]
private lemma c108 : Nat.count Nat.Prime 6912 = 889 := by rw [show 6912 = 6848 + 2 ^ 6 from rfl, countSpan2_eq 6 6848 (by omega), c107, show countSpan2 6 6848 = 8 from rfl]
private lemma c109 : Nat.count Nat.Prime 6976 = 896 := by rw [show 6976 = 6912 + 2 ^ 6 from rfl, countSpan2_eq 6 6912 (by omega), c108, show countSpan2 6 6912 = 7 from rfl]
private lemma c110 : Nat.count Nat.Prime 7040 = 905 := by rw [show 7040 = 6976 + 2 ^ 6 from rfl, countSpan2_eq 6 6976 (by omega), c109, show countSpan2 6 6976 = 9 from rfl]
private lemma c111 : Nat.count Nat.Prime 7104 = 910 := by rw [show 7104 = 7040 + 2 ^ 6 from rfl, countSpan2_eq 6 7040 (by omega), c110, show countSpan2 6 7040 = 5 from rfl]
private lemma c112 : Nat.count Nat.Prime 7168 = 916 := by rw [show 7168 = 7104 + 2 ^ 6 from rfl, countSpan2_eq 6 7104 (by omega), c111, show countSpan2 6 7104 = 6 from rfl]
private lemma c113 : Nat.count Nat.Prime 7232 = 924 := by rw [show 7232 = 7168 + 2 ^ 6 from rfl, countSpan2_eq 6 7168 (by omega), c112, show countSpan2 6 7168 = 8 from rfl]
private lemma c114 : Nat.count Nat.Prime 7296 = 929 := by rw [show 7296 = 7232 + 2 ^ 6 from rfl, countSpan2_eq 6 7232 (by omega), c113, show countSpan2 6 7232 = 5 from rfl]
private lemma c115 : Nat.count Nat.Prime 7360 = 937 := by rw [show 7360 = 7296 + 2 ^ 6 from rfl, countSpan2_eq 6 7296 (by omega), c114, show countSpan2 6 7296 = 8 from rfl]
private lemma c116 : Nat.count Nat.Prime 7424 = 941 := by rw [show 7424 = 7360 + 2 ^ 6 from rfl, countSpan2_eq 6 7360 (by omega), c115, show countSpan2 6 7360 = 4 from rfl]
private lemma c117 : Nat.count Nat.Prime 7488 = 948 := by rw [show 7488 = 7424 + 2 ^ 6 from rfl, countSpan2_eq 6 7424 (by omega), c116, show countSpan2 6 7424 = 7 from rfl]
private lemma c118 : Nat.count Nat.Prime 7552 = 958 := by rw [show 7552 = 7488 + 2 ^ 6 from rfl, countSpan2_eq 6 7488 (by omega), c117, show countSpan2 6 7488 = 10 from rfl]
private lemma c119 : Nat.count Nat.Prime 7616 = 967 := by rw [show 7616 = 7552 + 2 ^ 6 from rfl, countSpan2_eq 6 7552 (by omega), c118, show countSpan2 6 7552 = 9 from rfl]

private lemma p1 : 1 ≤ 1 ∧ prime (1 ^ 2) = 2 := by
  have hp : Nat.Prime 2 := by norm_num
  have hc : Nat.count Nat.Prime 0 = 0 := c0
  replace hc : Nat.count Nat.Prime 2 = 0 := by rw [show 2 = 0 + 2 ^ 1 from rfl, countSpan2_eq 1 0 (by omega), hc, show countSpan2 1 0 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (1 : ℕ) ^ 2 - 1 = 0 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p2 : 1 ≤ 2 ∧ prime (2 ^ 2) = 7 := by
  have hp : Nat.Prime 7 := by norm_num
  have hc : Nat.count Nat.Prime 0 = 0 := c0
  replace hc : Nat.count Nat.Prime 4 = 2 := by rw [show 4 = 0 + 2 ^ 2 from rfl, countSpan2_eq 2 0 (by omega), hc, show countSpan2 2 0 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 6 = 3 := by rw [show 6 = 4 + 2 ^ 1 from rfl, countSpan2_eq 1 4 (by omega), hc, show countSpan2 1 4 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 7 = 3 := by rw [show 7 = 6 + 2 ^ 0 from rfl, countSpan2_eq 0 6 (by omega), hc, show countSpan2 0 6 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (2 : ℕ) ^ 2 - 1 = 3 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p3 : 1 ≤ 3 ∧ prime (3 ^ 2) = 23 := by
  have hp : Nat.Prime 23 := by norm_num
  have hc : Nat.count Nat.Prime 0 = 0 := c0
  replace hc : Nat.count Nat.Prime 16 = 6 := by rw [show 16 = 0 + 2 ^ 4 from rfl, countSpan2_eq 4 0 (by omega), hc, show countSpan2 4 0 = 6 from rfl]
  replace hc : Nat.count Nat.Prime 20 = 8 := by rw [show 20 = 16 + 2 ^ 2 from rfl, countSpan2_eq 2 16 (by omega), hc, show countSpan2 2 16 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 22 = 8 := by rw [show 22 = 20 + 2 ^ 1 from rfl, countSpan2_eq 1 20 (by omega), hc, show countSpan2 1 20 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 23 = 8 := by rw [show 23 = 22 + 2 ^ 0 from rfl, countSpan2_eq 0 22 (by omega), hc, show countSpan2 0 22 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (3 : ℕ) ^ 2 - 1 = 8 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p4 : 1 ≤ 4 ∧ prime (4 ^ 2) = 53 := by
  have hp : Nat.Prime 53 := by norm_num
  have hc : Nat.count Nat.Prime 0 = 0 := c0
  replace hc : Nat.count Nat.Prime 32 = 11 := by rw [show 32 = 0 + 2 ^ 5 from rfl, countSpan2_eq 5 0 (by omega), hc, show countSpan2 5 0 = 11 from rfl]
  replace hc : Nat.count Nat.Prime 48 = 15 := by rw [show 48 = 32 + 2 ^ 4 from rfl, countSpan2_eq 4 32 (by omega), hc, show countSpan2 4 32 = 4 from rfl]
  replace hc : Nat.count Nat.Prime 52 = 15 := by rw [show 52 = 48 + 2 ^ 2 from rfl, countSpan2_eq 2 48 (by omega), hc, show countSpan2 2 48 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 53 = 15 := by rw [show 53 = 52 + 2 ^ 0 from rfl, countSpan2_eq 0 52 (by omega), hc, show countSpan2 0 52 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (4 : ℕ) ^ 2 - 1 = 15 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p5 : 1 ≤ 5 ∧ prime (5 ^ 2) = 97 := by
  have hp : Nat.Prime 97 := by norm_num
  have hc : Nat.count Nat.Prime 64 = 18 := c1
  replace hc : Nat.count Nat.Prime 96 = 24 := by rw [show 96 = 64 + 2 ^ 5 from rfl, countSpan2_eq 5 64 (by omega), hc, show countSpan2 5 64 = 6 from rfl]
  replace hc : Nat.count Nat.Prime 97 = 24 := by rw [show 97 = 96 + 2 ^ 0 from rfl, countSpan2_eq 0 96 (by omega), hc, show countSpan2 0 96 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (5 : ℕ) ^ 2 - 1 = 24 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p6 : 1 ≤ 6 ∧ prime (6 ^ 2) = 151 := by
  have hp : Nat.Prime 151 := by norm_num
  have hc : Nat.count Nat.Prime 128 = 31 := c2
  replace hc : Nat.count Nat.Prime 144 = 34 := by rw [show 144 = 128 + 2 ^ 4 from rfl, countSpan2_eq 4 128 (by omega), hc, show countSpan2 4 128 = 3 from rfl]
  replace hc : Nat.count Nat.Prime 148 = 34 := by rw [show 148 = 144 + 2 ^ 2 from rfl, countSpan2_eq 2 144 (by omega), hc, show countSpan2 2 144 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 150 = 35 := by rw [show 150 = 148 + 2 ^ 1 from rfl, countSpan2_eq 1 148 (by omega), hc, show countSpan2 1 148 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 151 = 35 := by rw [show 151 = 150 + 2 ^ 0 from rfl, countSpan2_eq 0 150 (by omega), hc, show countSpan2 0 150 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (6 : ℕ) ^ 2 - 1 = 35 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p7 : 1 ≤ 7 ∧ prime (7 ^ 2) = 227 := by
  have hp : Nat.Prime 227 := by norm_num
  have hc : Nat.count Nat.Prime 192 = 43 := c3
  replace hc : Nat.count Nat.Prime 224 = 48 := by rw [show 224 = 192 + 2 ^ 5 from rfl, countSpan2_eq 5 192 (by omega), hc, show countSpan2 5 192 = 5 from rfl]
  replace hc : Nat.count Nat.Prime 226 = 48 := by rw [show 226 = 224 + 2 ^ 1 from rfl, countSpan2_eq 1 224 (by omega), hc, show countSpan2 1 224 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 227 = 48 := by rw [show 227 = 226 + 2 ^ 0 from rfl, countSpan2_eq 0 226 (by omega), hc, show countSpan2 0 226 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (7 : ℕ) ^ 2 - 1 = 48 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p8 : 1 ≤ 8 ∧ prime (8 ^ 2) = 311 := by
  have hp : Nat.Prime 311 := by norm_num
  have hc : Nat.count Nat.Prime 256 = 54 := c4
  replace hc : Nat.count Nat.Prime 288 = 61 := by rw [show 288 = 256 + 2 ^ 5 from rfl, countSpan2_eq 5 256 (by omega), hc, show countSpan2 5 256 = 7 from rfl]
  replace hc : Nat.count Nat.Prime 304 = 62 := by rw [show 304 = 288 + 2 ^ 4 from rfl, countSpan2_eq 4 288 (by omega), hc, show countSpan2 4 288 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 308 = 63 := by rw [show 308 = 304 + 2 ^ 2 from rfl, countSpan2_eq 2 304 (by omega), hc, show countSpan2 2 304 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 310 = 63 := by rw [show 310 = 308 + 2 ^ 1 from rfl, countSpan2_eq 1 308 (by omega), hc, show countSpan2 1 308 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 311 = 63 := by rw [show 311 = 310 + 2 ^ 0 from rfl, countSpan2_eq 0 310 (by omega), hc, show countSpan2 0 310 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (8 : ℕ) ^ 2 - 1 = 63 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p9 : 1 ≤ 9 ∧ prime (9 ^ 2) = 419 := by
  have hp : Nat.Prime 419 := by norm_num
  have hc : Nat.count Nat.Prime 384 = 76 := c6
  replace hc : Nat.count Nat.Prime 416 = 80 := by rw [show 416 = 384 + 2 ^ 5 from rfl, countSpan2_eq 5 384 (by omega), hc, show countSpan2 5 384 = 4 from rfl]
  replace hc : Nat.count Nat.Prime 418 = 80 := by rw [show 418 = 416 + 2 ^ 1 from rfl, countSpan2_eq 1 416 (by omega), hc, show countSpan2 1 416 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 419 = 80 := by rw [show 419 = 418 + 2 ^ 0 from rfl, countSpan2_eq 0 418 (by omega), hc, show countSpan2 0 418 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (9 : ℕ) ^ 2 - 1 = 80 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p10 : 1 ≤ 10 ∧ prime (10 ^ 2) = 541 := by
  have hp : Nat.Prime 541 := by norm_num
  have hc : Nat.count Nat.Prime 512 = 97 := c8
  replace hc : Nat.count Nat.Prime 528 = 99 := by rw [show 528 = 512 + 2 ^ 4 from rfl, countSpan2_eq 4 512 (by omega), hc, show countSpan2 4 512 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 536 = 99 := by rw [show 536 = 528 + 2 ^ 3 from rfl, countSpan2_eq 3 528 (by omega), hc, show countSpan2 3 528 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 540 = 99 := by rw [show 540 = 536 + 2 ^ 2 from rfl, countSpan2_eq 2 536 (by omega), hc, show countSpan2 2 536 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 541 = 99 := by rw [show 541 = 540 + 2 ^ 0 from rfl, countSpan2_eq 0 540 (by omega), hc, show countSpan2 0 540 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (10 : ℕ) ^ 2 - 1 = 99 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p11 : 1 ≤ 11 ∧ prime (11 ^ 2) = 661 := by
  have hp : Nat.Prime 661 := by norm_num
  have hc : Nat.count Nat.Prime 640 = 115 := c10
  replace hc : Nat.count Nat.Prime 656 = 119 := by rw [show 656 = 640 + 2 ^ 4 from rfl, countSpan2_eq 4 640 (by omega), hc, show countSpan2 4 640 = 4 from rfl]
  replace hc : Nat.count Nat.Prime 660 = 120 := by rw [show 660 = 656 + 2 ^ 2 from rfl, countSpan2_eq 2 656 (by omega), hc, show countSpan2 2 656 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 661 = 120 := by rw [show 661 = 660 + 2 ^ 0 from rfl, countSpan2_eq 0 660 (by omega), hc, show countSpan2 0 660 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (11 : ℕ) ^ 2 - 1 = 120 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p12 : 1 ≤ 12 ∧ prime (12 ^ 2) = 827 := by
  have hp : Nat.Prime 827 := by norm_num
  have hc : Nat.count Nat.Prime 768 = 135 := c12
  replace hc : Nat.count Nat.Prime 800 = 139 := by rw [show 800 = 768 + 2 ^ 5 from rfl, countSpan2_eq 5 768 (by omega), hc, show countSpan2 5 768 = 4 from rfl]
  replace hc : Nat.count Nat.Prime 816 = 141 := by rw [show 816 = 800 + 2 ^ 4 from rfl, countSpan2_eq 4 800 (by omega), hc, show countSpan2 4 800 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 824 = 143 := by rw [show 824 = 816 + 2 ^ 3 from rfl, countSpan2_eq 3 816 (by omega), hc, show countSpan2 3 816 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 826 = 143 := by rw [show 826 = 824 + 2 ^ 1 from rfl, countSpan2_eq 1 824 (by omega), hc, show countSpan2 1 824 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 827 = 143 := by rw [show 827 = 826 + 2 ^ 0 from rfl, countSpan2_eq 0 826 (by omega), hc, show countSpan2 0 826 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (12 : ℕ) ^ 2 - 1 = 143 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p13 : 1 ≤ 13 ∧ prime (13 ^ 2) = 1009 := by
  have hp : Nat.Prime 1009 := by norm_num
  have hc : Nat.count Nat.Prime 960 = 162 := c15
  replace hc : Nat.count Nat.Prime 992 = 167 := by rw [show 992 = 960 + 2 ^ 5 from rfl, countSpan2_eq 5 960 (by omega), hc, show countSpan2 5 960 = 5 from rfl]
  replace hc : Nat.count Nat.Prime 1008 = 168 := by rw [show 1008 = 992 + 2 ^ 4 from rfl, countSpan2_eq 4 992 (by omega), hc, show countSpan2 4 992 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 1009 = 168 := by rw [show 1009 = 1008 + 2 ^ 0 from rfl, countSpan2_eq 0 1008 (by omega), hc, show countSpan2 0 1008 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (13 : ℕ) ^ 2 - 1 = 168 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p14 : 1 ≤ 14 ∧ prime (14 ^ 2) = 1193 := by
  have hp : Nat.Prime 1193 := by norm_num
  have hc : Nat.count Nat.Prime 1152 = 190 := c18
  replace hc : Nat.count Nat.Prime 1184 = 194 := by rw [show 1184 = 1152 + 2 ^ 5 from rfl, countSpan2_eq 5 1152 (by omega), hc, show countSpan2 5 1152 = 4 from rfl]
  replace hc : Nat.count Nat.Prime 1192 = 195 := by rw [show 1192 = 1184 + 2 ^ 3 from rfl, countSpan2_eq 3 1184 (by omega), hc, show countSpan2 3 1184 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 1193 = 195 := by rw [show 1193 = 1192 + 2 ^ 0 from rfl, countSpan2_eq 0 1192 (by omega), hc, show countSpan2 0 1192 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (14 : ℕ) ^ 2 - 1 = 195 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p15 : 1 ≤ 15 ∧ prime (15 ^ 2) = 1427 := by
  have hp : Nat.Prime 1427 := by norm_num
  have hc : Nat.count Nat.Prime 1408 = 222 := c22
  replace hc : Nat.count Nat.Prime 1424 = 224 := by rw [show 1424 = 1408 + 2 ^ 4 from rfl, countSpan2_eq 4 1408 (by omega), hc, show countSpan2 4 1408 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 1426 = 224 := by rw [show 1426 = 1424 + 2 ^ 1 from rfl, countSpan2_eq 1 1424 (by omega), hc, show countSpan2 1 1424 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 1427 = 224 := by rw [show 1427 = 1426 + 2 ^ 0 from rfl, countSpan2_eq 0 1426 (by omega), hc, show countSpan2 0 1426 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (15 : ℕ) ^ 2 - 1 = 224 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p16 : 1 ≤ 16 ∧ prime (16 ^ 2) = 1619 := by
  have hp : Nat.Prime 1619 := by norm_num
  have hc : Nat.count Nat.Prime 1600 = 251 := c25
  replace hc : Nat.count Nat.Prime 1616 = 255 := by rw [show 1616 = 1600 + 2 ^ 4 from rfl, countSpan2_eq 4 1600 (by omega), hc, show countSpan2 4 1600 = 4 from rfl]
  replace hc : Nat.count Nat.Prime 1618 = 255 := by rw [show 1618 = 1616 + 2 ^ 1 from rfl, countSpan2_eq 1 1616 (by omega), hc, show countSpan2 1 1616 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 1619 = 255 := by rw [show 1619 = 1618 + 2 ^ 0 from rfl, countSpan2_eq 0 1618 (by omega), hc, show countSpan2 0 1618 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (16 : ℕ) ^ 2 - 1 = 255 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p17 : 1 ≤ 17 ∧ prime (17 ^ 2) = 1879 := by
  have hp : Nat.Prime 1879 := by norm_num
  have hc : Nat.count Nat.Prime 1856 = 283 := c29
  replace hc : Nat.count Nat.Prime 1872 = 286 := by rw [show 1872 = 1856 + 2 ^ 4 from rfl, countSpan2_eq 4 1856 (by omega), hc, show countSpan2 4 1856 = 3 from rfl]
  replace hc : Nat.count Nat.Prime 1876 = 287 := by rw [show 1876 = 1872 + 2 ^ 2 from rfl, countSpan2_eq 2 1872 (by omega), hc, show countSpan2 2 1872 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 1878 = 288 := by rw [show 1878 = 1876 + 2 ^ 1 from rfl, countSpan2_eq 1 1876 (by omega), hc, show countSpan2 1 1876 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 1879 = 288 := by rw [show 1879 = 1878 + 2 ^ 0 from rfl, countSpan2_eq 0 1878 (by omega), hc, show countSpan2 0 1878 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (17 : ℕ) ^ 2 - 1 = 288 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p18 : 1 ≤ 18 ∧ prime (18 ^ 2) = 2143 := by
  have hp : Nat.Prime 2143 := by norm_num
  have hc : Nat.count Nat.Prime 2112 = 318 := c33
  replace hc : Nat.count Nat.Prime 2128 = 319 := by rw [show 2128 = 2112 + 2 ^ 4 from rfl, countSpan2_eq 4 2112 (by omega), hc, show countSpan2 4 2112 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 2136 = 321 := by rw [show 2136 = 2128 + 2 ^ 3 from rfl, countSpan2_eq 3 2128 (by omega), hc, show countSpan2 3 2128 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 2140 = 322 := by rw [show 2140 = 2136 + 2 ^ 2 from rfl, countSpan2_eq 2 2136 (by omega), hc, show countSpan2 2 2136 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 2142 = 323 := by rw [show 2142 = 2140 + 2 ^ 1 from rfl, countSpan2_eq 1 2140 (by omega), hc, show countSpan2 1 2140 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 2143 = 323 := by rw [show 2143 = 2142 + 2 ^ 0 from rfl, countSpan2_eq 0 2142 (by omega), hc, show countSpan2 0 2142 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (18 : ℕ) ^ 2 - 1 = 323 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p19 : 1 ≤ 19 ∧ prime (19 ^ 2) = 2437 := by
  have hp : Nat.Prime 2437 := by norm_num
  have hc : Nat.count Nat.Prime 2432 = 360 := c38
  replace hc : Nat.count Nat.Prime 2436 = 360 := by rw [show 2436 = 2432 + 2 ^ 2 from rfl, countSpan2_eq 2 2432 (by omega), hc, show countSpan2 2 2432 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 2437 = 360 := by rw [show 2437 = 2436 + 2 ^ 0 from rfl, countSpan2_eq 0 2436 (by omega), hc, show countSpan2 0 2436 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (19 : ℕ) ^ 2 - 1 = 360 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p20 : 1 ≤ 20 ∧ prime (20 ^ 2) = 2741 := by
  have hp : Nat.Prime 2741 := by norm_num
  have hc : Nat.count Nat.Prime 2688 = 390 := c42
  replace hc : Nat.count Nat.Prime 2720 = 397 := by rw [show 2720 = 2688 + 2 ^ 5 from rfl, countSpan2_eq 5 2688 (by omega), hc, show countSpan2 5 2688 = 7 from rfl]
  replace hc : Nat.count Nat.Prime 2736 = 399 := by rw [show 2736 = 2720 + 2 ^ 4 from rfl, countSpan2_eq 4 2720 (by omega), hc, show countSpan2 4 2720 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 2740 = 399 := by rw [show 2740 = 2736 + 2 ^ 2 from rfl, countSpan2_eq 2 2736 (by omega), hc, show countSpan2 2 2736 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 2741 = 399 := by rw [show 2741 = 2740 + 2 ^ 0 from rfl, countSpan2_eq 0 2740 (by omega), hc, show countSpan2 0 2740 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (20 : ℕ) ^ 2 - 1 = 399 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p21 : 1 ≤ 21 ∧ prime (21 ^ 2) = 3083 := by
  have hp : Nat.Prime 3083 := by norm_num
  have hc : Nat.count Nat.Prime 3072 = 439 := c48
  replace hc : Nat.count Nat.Prime 3080 = 440 := by rw [show 3080 = 3072 + 2 ^ 3 from rfl, countSpan2_eq 3 3072 (by omega), hc, show countSpan2 3 3072 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 3082 = 440 := by rw [show 3082 = 3080 + 2 ^ 1 from rfl, countSpan2_eq 1 3080 (by omega), hc, show countSpan2 1 3080 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 3083 = 440 := by rw [show 3083 = 3082 + 2 ^ 0 from rfl, countSpan2_eq 0 3082 (by omega), hc, show countSpan2 0 3082 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (21 : ℕ) ^ 2 - 1 = 440 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p22 : 1 ≤ 22 ∧ prime (22 ^ 2) = 3461 := by
  have hp : Nat.Prime 3461 := by norm_num
  have hc : Nat.count Nat.Prime 3456 = 482 := c54
  replace hc : Nat.count Nat.Prime 3460 = 483 := by rw [show 3460 = 3456 + 2 ^ 2 from rfl, countSpan2_eq 2 3456 (by omega), hc, show countSpan2 2 3456 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 3461 = 483 := by rw [show 3461 = 3460 + 2 ^ 0 from rfl, countSpan2_eq 0 3460 (by omega), hc, show countSpan2 0 3460 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (22 : ℕ) ^ 2 - 1 = 483 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p23 : 1 ≤ 23 ∧ prime (23 ^ 2) = 3803 := by
  have hp : Nat.Prime 3803 := by norm_num
  have hc : Nat.count Nat.Prime 3776 = 525 := c59
  replace hc : Nat.count Nat.Prime 3792 = 526 := by rw [show 3792 = 3776 + 2 ^ 4 from rfl, countSpan2_eq 4 3776 (by omega), hc, show countSpan2 4 3776 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 3800 = 528 := by rw [show 3800 = 3792 + 2 ^ 3 from rfl, countSpan2_eq 3 3792 (by omega), hc, show countSpan2 3 3792 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 3802 = 528 := by rw [show 3802 = 3800 + 2 ^ 1 from rfl, countSpan2_eq 1 3800 (by omega), hc, show countSpan2 1 3800 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 3803 = 528 := by rw [show 3803 = 3802 + 2 ^ 0 from rfl, countSpan2_eq 0 3802 (by omega), hc, show countSpan2 0 3802 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (23 : ℕ) ^ 2 - 1 = 528 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p24 : 1 ≤ 24 ∧ prime (24 ^ 2) = 4211 := by
  have hp : Nat.Prime 4211 := by norm_num
  have hc : Nat.count Nat.Prime 4160 = 573 := c65
  replace hc : Nat.count Nat.Prime 4192 = 574 := by rw [show 4192 = 4160 + 2 ^ 5 from rfl, countSpan2_eq 5 4160 (by omega), hc, show countSpan2 5 4160 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 4208 = 575 := by rw [show 4208 = 4192 + 2 ^ 4 from rfl, countSpan2_eq 4 4192 (by omega), hc, show countSpan2 4 4192 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 4210 = 575 := by rw [show 4210 = 4208 + 2 ^ 1 from rfl, countSpan2_eq 1 4208 (by omega), hc, show countSpan2 1 4208 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 4211 = 575 := by rw [show 4211 = 4210 + 2 ^ 0 from rfl, countSpan2_eq 0 4210 (by omega), hc, show countSpan2 0 4210 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (24 : ℕ) ^ 2 - 1 = 575 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p25 : 1 ≤ 25 ∧ prime (25 ^ 2) = 4637 := by
  have hp : Nat.Prime 4637 := by norm_num
  have hc : Nat.count Nat.Prime 4608 = 623 := c72
  replace hc : Nat.count Nat.Prime 4624 = 624 := by rw [show 4624 = 4608 + 2 ^ 4 from rfl, countSpan2_eq 4 4608 (by omega), hc, show countSpan2 4 4608 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 4632 = 624 := by rw [show 4632 = 4624 + 2 ^ 3 from rfl, countSpan2_eq 3 4624 (by omega), hc, show countSpan2 3 4624 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 4636 = 624 := by rw [show 4636 = 4632 + 2 ^ 2 from rfl, countSpan2_eq 2 4632 (by omega), hc, show countSpan2 2 4632 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 4637 = 624 := by rw [show 4637 = 4636 + 2 ^ 0 from rfl, countSpan2_eq 0 4636 (by omega), hc, show countSpan2 0 4636 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (25 : ℕ) ^ 2 - 1 = 624 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p26 : 1 ≤ 26 ∧ prime (26 ^ 2) = 5051 := by
  have hp : Nat.Prime 5051 := by norm_num
  have hc : Nat.count Nat.Prime 4992 = 667 := c78
  replace hc : Nat.count Nat.Prime 5024 = 674 := by rw [show 5024 = 4992 + 2 ^ 5 from rfl, countSpan2_eq 5 4992 (by omega), hc, show countSpan2 5 4992 = 7 from rfl]
  replace hc : Nat.count Nat.Prime 5040 = 675 := by rw [show 5040 = 5024 + 2 ^ 4 from rfl, countSpan2_eq 4 5024 (by omega), hc, show countSpan2 4 5024 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 5048 = 675 := by rw [show 5048 = 5040 + 2 ^ 3 from rfl, countSpan2_eq 3 5040 (by omega), hc, show countSpan2 3 5040 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 5050 = 675 := by rw [show 5050 = 5048 + 2 ^ 1 from rfl, countSpan2_eq 1 5048 (by omega), hc, show countSpan2 1 5048 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 5051 = 675 := by rw [show 5051 = 5050 + 2 ^ 0 from rfl, countSpan2_eq 0 5050 (by omega), hc, show countSpan2 0 5050 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (26 : ℕ) ^ 2 - 1 = 675 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p27 : 1 ≤ 27 ∧ prime (27 ^ 2) = 5519 := by
  have hp : Nat.Prime 5519 := by norm_num
  have hc : Nat.count Nat.Prime 5504 = 727 := c86
  replace hc : Nat.count Nat.Prime 5512 = 728 := by rw [show 5512 = 5504 + 2 ^ 3 from rfl, countSpan2_eq 3 5504 (by omega), hc, show countSpan2 3 5504 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 5516 = 728 := by rw [show 5516 = 5512 + 2 ^ 2 from rfl, countSpan2_eq 2 5512 (by omega), hc, show countSpan2 2 5512 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 5518 = 728 := by rw [show 5518 = 5516 + 2 ^ 1 from rfl, countSpan2_eq 1 5516 (by omega), hc, show countSpan2 1 5516 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 5519 = 728 := by rw [show 5519 = 5518 + 2 ^ 0 from rfl, countSpan2_eq 0 5518 (by omega), hc, show countSpan2 0 5518 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (27 : ℕ) ^ 2 - 1 = 728 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p28 : 1 ≤ 28 ∧ prime (28 ^ 2) = 6007 := by
  have hp : Nat.Prime 6007 := by norm_num
  have hc : Nat.count Nat.Prime 5952 = 780 := c93
  replace hc : Nat.count Nat.Prime 5984 = 782 := by rw [show 5984 = 5952 + 2 ^ 5 from rfl, countSpan2_eq 5 5952 (by omega), hc, show countSpan2 5 5952 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 6000 = 783 := by rw [show 6000 = 5984 + 2 ^ 4 from rfl, countSpan2_eq 4 5984 (by omega), hc, show countSpan2 4 5984 = 1 from rfl]
  replace hc : Nat.count Nat.Prime 6004 = 783 := by rw [show 6004 = 6000 + 2 ^ 2 from rfl, countSpan2_eq 2 6000 (by omega), hc, show countSpan2 2 6000 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 6006 = 783 := by rw [show 6006 = 6004 + 2 ^ 1 from rfl, countSpan2_eq 1 6004 (by omega), hc, show countSpan2 1 6004 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 6007 = 783 := by rw [show 6007 = 6006 + 2 ^ 0 from rfl, countSpan2_eq 0 6006 (by omega), hc, show countSpan2 0 6006 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (28 : ℕ) ^ 2 - 1 = 783 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p29 : 1 ≤ 29 ∧ prime (29 ^ 2) = 6481 := by
  have hp : Nat.Prime 6481 := by norm_num
  have hc : Nat.count Nat.Prime 6464 = 838 := c101
  replace hc : Nat.count Nat.Prime 6480 = 840 := by rw [show 6480 = 6464 + 2 ^ 4 from rfl, countSpan2_eq 4 6464 (by omega), hc, show countSpan2 4 6464 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 6481 = 840 := by rw [show 6481 = 6480 + 2 ^ 0 from rfl, countSpan2_eq 0 6480 (by omega), hc, show countSpan2 0 6480 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (29 : ℕ) ^ 2 - 1 = 840 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p30 : 1 ≤ 30 ∧ prime (30 ^ 2) = 6997 := by
  have hp : Nat.Prime 6997 := by norm_num
  have hc : Nat.count Nat.Prime 6976 = 896 := c109
  replace hc : Nat.count Nat.Prime 6992 = 899 := by rw [show 6992 = 6976 + 2 ^ 4 from rfl, countSpan2_eq 4 6976 (by omega), hc, show countSpan2 4 6976 = 3 from rfl]
  replace hc : Nat.count Nat.Prime 6996 = 899 := by rw [show 6996 = 6992 + 2 ^ 2 from rfl, countSpan2_eq 2 6992 (by omega), hc, show countSpan2 2 6992 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 6997 = 899 := by rw [show 6997 = 6996 + 2 ^ 0 from rfl, countSpan2_eq 0 6996 (by omega), hc, show countSpan2 0 6996 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (30 : ℕ) ^ 2 - 1 = 899 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma p31 : 1 ≤ 31 ∧ prime (31 ^ 2) = 7573 := by
  have hp : Nat.Prime 7573 := by norm_num
  have hc : Nat.count Nat.Prime 7552 = 958 := c118
  replace hc : Nat.count Nat.Prime 7568 = 960 := by rw [show 7568 = 7552 + 2 ^ 4 from rfl, countSpan2_eq 4 7552 (by omega), hc, show countSpan2 4 7552 = 2 from rfl]
  replace hc : Nat.count Nat.Prime 7572 = 960 := by rw [show 7572 = 7568 + 2 ^ 2 from rfl, countSpan2_eq 2 7568 (by omega), hc, show countSpan2 2 7568 = 0 from rfl]
  replace hc : Nat.count Nat.Prime 7573 = 960 := by rw [show 7573 = 7572 + 2 ^ 0 from rfl, countSpan2_eq 0 7572 (by omega), hc, show countSpan2 0 7572 = 0 from rfl]
  exact ⟨by omega, by rw [prime, show (31 : ℕ) ^ 2 - 1 = 960 from rfl, ← hc, Nat.nth_count hp]⟩

private lemma range_0 (n : ℕ) (l0 : 3287 ≤ n) (r0 : n < 3383) : Target n := by
  rcases Nat.lt_or_ge n 3335 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 3311 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3299 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3293 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3290 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3288 with r6 | l6
       ·
        obtain rfl : n = 3287 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p2 p3 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3289 with r7 | l7
        ·
         obtain rfl : n = 3288 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p17 p25 rfl
        ·
         obtain rfl : n = 3289 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p10 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3291 with r6 | l6
       ·
        obtain rfl : n = 3290 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p12 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3292 with r7 | l7
        ·
         obtain rfl : n = 3291 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p5 p29 rfl
        ·
         obtain rfl : n = 3292 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p6 p9 p28 rfl
     ·
      rcases Nat.lt_or_ge n 3296 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3294 with r6 | l6
       ·
        obtain rfl : n = 3293 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p14 p17 p22 rfl
       ·
        rcases Nat.lt_or_ge n 3295 with r7 | l7
        ·
         obtain rfl : n = 3294 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p13 p27 rfl
        ·
         obtain rfl : n = 3295 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p3 p20 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3297 with r6 | l6
       ·
        obtain rfl : n = 3296 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p5 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3298 with r7 | l7
        ·
         obtain rfl : n = 3297 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p4 p29 rfl
        ·
         obtain rfl : n = 3298 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p7 p12 p27 rfl
    ·
     rcases Nat.lt_or_ge n 3305 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3302 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3300 with r6 | l6
       ·
        obtain rfl : n = 3299 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p5 p15 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3301 with r7 | l7
        ·
         obtain rfl : n = 3300 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p9 p28 rfl
        ·
         obtain rfl : n = 3301 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p6 p18 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3303 with r6 | l6
       ·
        obtain rfl : n = 3302 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3304 with r7 | l7
        ·
         obtain rfl : n = 3303 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p11 p27 rfl
        ·
         obtain rfl : n = 3304 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p3 p5 p29 rfl
     ·
      rcases Nat.lt_or_ge n 3308 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3306 with r6 | l6
       ·
        obtain rfl : n = 3305 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p4 p4 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3307 with r7 | l7
        ·
         obtain rfl : n = 3306 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p15 p25 rfl
        ·
         obtain rfl : n = 3307 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p11 p18 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3309 with r6 | l6
       ·
        obtain rfl : n = 3308 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p12 p15 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3310 with r7 | l7
        ·
         obtain rfl : n = 3309 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p7 p19 p23 rfl
        ·
         obtain rfl : n = 3310 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p5 p17 p25 rfl
   ·
    rcases Nat.lt_or_ge n 3323 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3317 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3314 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3312 with r6 | l6
       ·
        obtain rfl : n = 3311 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p14 p16 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3313 with r7 | l7
        ·
         obtain rfl : n = 3312 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p5 p29 rfl
        ·
         obtain rfl : n = 3313 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p7 p12 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3315 with r6 | l6
       ·
        obtain rfl : n = 3314 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p20 p22 rfl
       ·
        rcases Nat.lt_or_ge n 3316 with r7 | l7
        ·
         obtain rfl : n = 3315 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p11 p18 p23 rfl
        ·
         obtain rfl : n = 3316 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p13 p27 rfl
     ·
      rcases Nat.lt_or_ge n 3320 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3318 with r6 | l6
       ·
        obtain rfl : n = 3317 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p4 p13 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3319 with r7 | l7
        ·
         obtain rfl : n = 3318 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p6 p29 rfl
        ·
         obtain rfl : n = 3319 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p5 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3321 with r6 | l6
       ·
        obtain rfl : n = 3320 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p4 p4 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3322 with r7 | l7
        ·
         obtain rfl : n = 3321 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p7 p8 p28 rfl
        ·
         obtain rfl : n = 3322 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p9 p20 p22 rfl
    ·
     rcases Nat.lt_or_ge n 3329 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3326 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3324 with r6 | l6
       ·
        obtain rfl : n = 3323 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p2 p6 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3325 with r7 | l7
        ·
         obtain rfl : n = 3324 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p20 p23 rfl
        ·
         obtain rfl : n = 3325 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p4 p20 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3327 with r6 | l6
       ·
        obtain rfl : n = 3326 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p19 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3328 with r7 | l7
        ·
         obtain rfl : n = 3327 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p15 p24 rfl
        ·
         obtain rfl : n = 3328 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p5 p11 p19 p22 rfl
     ·
      rcases Nat.lt_or_ge n 3332 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3330 with r6 | l6
       ·
        obtain rfl : n = 3329 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p12 p20 p21 rfl
       ·
        rcases Nat.lt_or_ge n 3331 with r7 | l7
        ·
         obtain rfl : n = 3330 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p9 p28 rfl
        ·
         obtain rfl : n = 3331 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p19 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3333 with r6 | l6
       ·
        obtain rfl : n = 3332 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p12 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3334 with r7 | l7
        ·
         obtain rfl : n = 3333 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p19 p23 rfl
        ·
         obtain rfl : n = 3334 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p3 p5 p10 p28 rfl
  ·
   rcases Nat.lt_or_ge n 3359 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3347 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3341 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3338 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3336 with r6 | l6
       ·
        obtain rfl : n = 3335 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p2 p9 p14 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3337 with r7 | l7
        ·
         obtain rfl : n = 3336 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p11 p28 rfl
        ·
         obtain rfl : n = 3337 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p16 p26 rfl
      ·
       rcases Nat.lt_or_ge n 3339 with r6 | l6
       ·
        obtain rfl : n = 3338 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p7 p9 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3340 with r7 | l7
        ·
         obtain rfl : n = 3339 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p19 p24 rfl
        ·
         obtain rfl : n = 3340 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p8 p12 p27 rfl
     ·
      rcases Nat.lt_or_ge n 3344 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3342 with r6 | l6
       ·
        obtain rfl : n = 3341 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p11 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3343 with r7 | l7
        ·
         obtain rfl : n = 3342 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p16 p26 rfl
        ·
         obtain rfl : n = 3343 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p13 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3345 with r6 | l6
       ·
        obtain rfl : n = 3344 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p8 p18 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3346 with r7 | l7
        ·
         obtain rfl : n = 3345 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p17 p25 rfl
        ·
         obtain rfl : n = 3346 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p4 p6 p29 rfl
    ·
     rcases Nat.lt_or_ge n 3353 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3350 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3348 with r6 | l6
       ·
        obtain rfl : n = 3347 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p3 p19 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3349 with r7 | l7
        ·
         obtain rfl : n = 3348 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p9 p11 p27 rfl
        ·
         obtain rfl : n = 3349 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p11 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3351 with r6 | l6
       ·
        obtain rfl : n = 3350 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p16 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3352 with r7 | l7
        ·
         obtain rfl : n = 3351 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p20 p23 rfl
        ·
         obtain rfl : n = 3352 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p12 p20 p21 rfl
     ·
      rcases Nat.lt_or_ge n 3356 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3354 with r6 | l6
       ·
        obtain rfl : n = 3353 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p6 p10 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3355 with r7 | l7
        ·
         obtain rfl : n = 3354 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p19 p24 rfl
        ·
         obtain rfl : n = 3355 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p8 p12 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3357 with r6 | l6
       ·
        obtain rfl : n = 3356 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p7 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3358 with r7 | l7
        ·
         obtain rfl : n = 3357 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p21 p21 rfl
        ·
         obtain rfl : n = 3358 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p1 p1 p14 p27 rfl
   ·
    rcases Nat.lt_or_ge n 3371 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3365 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3362 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3360 with r6 | l6
       ·
        obtain rfl : n = 3359 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p3 p6 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3361 with r7 | l7
        ·
         obtain rfl : n = 3360 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p19 p21 rfl
        ·
         obtain rfl : n = 3361 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p7 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3363 with r6 | l6
       ·
        obtain rfl : n = 3362 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p19 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3364 with r7 | l7
        ·
         obtain rfl : n = 3363 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p14 p27 rfl
        ·
         obtain rfl : n = 3364 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p4 p11 p28 rfl
     ·
      rcases Nat.lt_or_ge n 3368 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3366 with r6 | l6
       ·
        obtain rfl : n = 3365 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p4 p16 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3367 with r7 | l7
        ·
         obtain rfl : n = 3366 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p15 p25 rfl
        ·
         obtain rfl : n = 3367 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p7 p15 p16 p22 rfl
      ·
       rcases Nat.lt_or_ge n 3369 with r6 | l6
       ·
        obtain rfl : n = 3368 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p6 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3370 with r7 | l7
        ·
         obtain rfl : n = 3369 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p7 p29 rfl
        ·
         obtain rfl : n = 3370 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p7 p8 p20 p22 rfl
    ·
     rcases Nat.lt_or_ge n 3377 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3374 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3372 with r6 | l6
       ·
        obtain rfl : n = 3371 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p3 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3373 with r7 | l7
        ·
         obtain rfl : n = 3372 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p9 p28 rfl
        ·
         obtain rfl : n = 3373 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p4 p16 p26 rfl
      ·
       rcases Nat.lt_or_ge n 3375 with r6 | l6
       ·
        obtain rfl : n = 3374 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p11 p15 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3376 with r7 | l7
        ·
         obtain rfl : n = 3375 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p17 p25 rfl
        ·
         obtain rfl : n = 3376 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p19 p24 rfl
     ·
      rcases Nat.lt_or_ge n 3380 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3378 with r6 | l6
       ·
        obtain rfl : n = 3377 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p3 p7 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3379 with r7 | l7
        ·
         obtain rfl : n = 3378 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p9 p19 p23 rfl
        ·
         obtain rfl : n = 3379 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p11 p17 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3381 with r6 | l6
       ·
        obtain rfl : n = 3380 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p17 p19 p19 rfl
       ·
        rcases Nat.lt_or_ge n 3382 with r7 | l7
        ·
         obtain rfl : n = 3381 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p13 p27 rfl
        ·
         obtain rfl : n = 3382 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p5 p6 p17 p25 rfl

private lemma range_1 (n : ℕ) (l0 : 3383 ≤ n) (r0 : n < 3479) : Target n := by
  rcases Nat.lt_or_ge n 3431 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 3407 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3395 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3389 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3386 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3384 with r6 | l6
       ·
        obtain rfl : n = 3383 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p3 p7 p17 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3385 with r7 | l7
        ·
         obtain rfl : n = 3384 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p7 p29 rfl
        ·
         obtain rfl : n = 3385 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p17 p18 p20 rfl
      ·
       rcases Nat.lt_or_ge n 3387 with r6 | l6
       ·
        obtain rfl : n = 3386 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3388 with r7 | l7
        ·
         obtain rfl : n = 3387 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p16 p26 rfl
        ·
         obtain rfl : n = 3388 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p17 p19 p19 rfl
     ·
      rcases Nat.lt_or_ge n 3392 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3390 with r6 | l6
       ·
        obtain rfl : n = 3389 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3391 with r7 | l7
        ·
         obtain rfl : n = 3390 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p18 p24 rfl
        ·
         obtain rfl : n = 3391 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p7 p10 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3393 with r6 | l6
       ·
        obtain rfl : n = 3392 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p18 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3394 with r7 | l7
        ·
         obtain rfl : n = 3393 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p17 p18 p20 rfl
        ·
         obtain rfl : n = 3394 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p10 p19 p23 rfl
    ·
     rcases Nat.lt_or_ge n 3401 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3398 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3396 with r6 | l6
       ·
        obtain rfl : n = 3395 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p6 p6 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3397 with r7 | l7
        ·
         obtain rfl : n = 3396 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p14 p26 rfl
        ·
         obtain rfl : n = 3397 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p18 p25 rfl
      ·
       rcases Nat.lt_or_ge n 3399 with r6 | l6
       ·
        obtain rfl : n = 3398 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p8 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3400 with r7 | l7
        ·
         obtain rfl : n = 3399 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p7 p10 p28 rfl
        ·
         obtain rfl : n = 3400 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p7 p7 p12 p27 rfl
     ·
      rcases Nat.lt_or_ge n 3404 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3402 with r6 | l6
       ·
        obtain rfl : n = 3401 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p5 p7 p15 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3403 with r7 | l7
        ·
         obtain rfl : n = 3402 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p16 p25 rfl
        ·
         obtain rfl : n = 3403 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p8 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3405 with r6 | l6
       ·
        obtain rfl : n = 3404 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p10 p14 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3406 with r7 | l7
        ·
         obtain rfl : n = 3405 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p18 p25 rfl
        ·
         obtain rfl : n = 3406 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p5 p7 p29 rfl
   ·
    rcases Nat.lt_or_ge n 3419 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3413 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3410 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3408 with r6 | l6
       ·
        obtain rfl : n = 3407 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p4 p4 p7 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3409 with r7 | l7
        ·
         obtain rfl : n = 3408 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p14 p27 rfl
        ·
         obtain rfl : n = 3409 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p4 p14 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3411 with r6 | l6
       ·
        obtain rfl : n = 3410 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p10 p16 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3412 with r7 | l7
        ·
         obtain rfl : n = 3411 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p8 p29 rfl
        ·
         obtain rfl : n = 3412 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p7 p20 p23 rfl
     ·
      rcases Nat.lt_or_ge n 3416 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3414 with r6 | l6
       ·
        obtain rfl : n = 3413 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p6 p11 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3415 with r7 | l7
        ·
         obtain rfl : n = 3414 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p16 p26 rfl
        ·
         obtain rfl : n = 3415 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p6 p6 p13 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3417 with r6 | l6
       ·
        obtain rfl : n = 3416 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p5 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3418 with r7 | l7
        ·
         obtain rfl : n = 3417 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p17 p25 rfl
        ·
         obtain rfl : n = 3418 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p4 p6 p6 p29 rfl
    ·
     rcases Nat.lt_or_ge n 3425 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3422 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3420 with r6 | l6
       ·
        obtain rfl : n = 3419 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p1 p1 p12 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3421 with r7 | l7
        ·
         obtain rfl : n = 3420 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p18 p25 rfl
        ·
         obtain rfl : n = 3421 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p6 p11 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3423 with r6 | l6
       ·
        obtain rfl : n = 3422 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p6 p16 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3424 with r7 | l7
        ·
         obtain rfl : n = 3423 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p13 p27 rfl
        ·
         obtain rfl : n = 3424 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p12 p28 rfl
     ·
      rcases Nat.lt_or_ge n 3428 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3426 with r6 | l6
       ·
        obtain rfl : n = 3425 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p8 p17 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3427 with r7 | l7
        ·
         obtain rfl : n = 3426 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p8 p29 rfl
        ·
         obtain rfl : n = 3427 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p14 p15 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3429 with r6 | l6
       ·
        obtain rfl : n = 3428 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p15 p16 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3430 with r7 | l7
        ·
         obtain rfl : n = 3429 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p5 p7 p29 rfl
        ·
         obtain rfl : n = 3430 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p5 p17 p18 p20 rfl
  ·
   rcases Nat.lt_or_ge n 3455 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3443 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3437 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3434 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3432 with r6 | l6
       ·
        obtain rfl : n = 3431 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p2 p8 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3433 with r7 | l7
        ·
         obtain rfl : n = 3432 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p12 p28 rfl
        ·
         obtain rfl : n = 3433 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p7 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3435 with r6 | l6
       ·
        obtain rfl : n = 3434 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p8 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3436 with r7 | l7
        ·
         obtain rfl : n = 3435 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p14 p27 rfl
        ·
         obtain rfl : n = 3436 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p15 p16 p23 rfl
     ·
      rcases Nat.lt_or_ge n 3440 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3438 with r6 | l6
       ·
        obtain rfl : n = 3437 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p6 p16 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3439 with r7 | l7
        ·
         obtain rfl : n = 3438 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p11 p15 p25 rfl
        ·
         obtain rfl : n = 3439 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p8 p20 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3441 with r6 | l6
       ·
        obtain rfl : n = 3440 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p3 p12 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3442 with r7 | l7
        ·
         obtain rfl : n = 3441 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p19 p24 rfl
        ·
         obtain rfl : n = 3442 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p5 p18 p25 rfl
    ·
     rcases Nat.lt_or_ge n 3449 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3446 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3444 with r6 | l6
       ·
        obtain rfl : n = 3443 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p6 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3445 with r7 | l7
        ·
         obtain rfl : n = 3444 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p8 p9 p28 rfl
        ·
         obtain rfl : n = 3445 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p21 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3447 with r6 | l6
       ·
        obtain rfl : n = 3446 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p8 p13 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3448 with r7 | l7
        ·
         obtain rfl : n = 3447 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p12 p28 rfl
        ·
         obtain rfl : n = 3448 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p8 p29 rfl
     ·
      rcases Nat.lt_or_ge n 3452 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3450 with r6 | l6
       ·
        obtain rfl : n = 3449 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p12 p15 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3451 with r7 | l7
        ·
         obtain rfl : n = 3450 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p21 p23 rfl
        ·
         obtain rfl : n = 3451 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p7 p11 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3453 with r6 | l6
       ·
        obtain rfl : n = 3452 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p9 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3454 with r7 | l7
        ·
         obtain rfl : n = 3453 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p5 p14 p27 rfl
        ·
         obtain rfl : n = 3454 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p11 p19 p23 rfl
   ·
    rcases Nat.lt_or_ge n 3467 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3461 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3458 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3456 with r6 | l6
       ·
        obtain rfl : n = 3455 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p3 p4 p12 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3457 with r7 | l7
        ·
         obtain rfl : n = 3456 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p14 p26 rfl
        ·
         obtain rfl : n = 3457 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p9 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3459 with r6 | l6
       ·
        obtain rfl : n = 3458 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p21 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3460 with r7 | l7
        ·
         obtain rfl : n = 3459 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p7 p11 p28 rfl
        ·
         obtain rfl : n = 3460 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p7 p16 p26 rfl
     ·
      rcases Nat.lt_or_ge n 3464 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3462 with r6 | l6
       ·
        obtain rfl : n = 3461 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p6 p7 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3463 with r7 | l7
        ·
         obtain rfl : n = 3462 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p16 p25 rfl
        ·
         obtain rfl : n = 3463 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p22 p22 rfl
      ·
       rcases Nat.lt_or_ge n 3465 with r6 | l6
       ·
        obtain rfl : n = 3464 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p11 p14 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3466 with r7 | l7
        ·
         obtain rfl : n = 3465 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p9 p29 rfl
        ·
         obtain rfl : n = 3466 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p3 p21 p23 rfl
    ·
     rcases Nat.lt_or_ge n 3473 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3470 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3468 with r6 | l6
       ·
        obtain rfl : n = 3467 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p1 p1 p17 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3469 with r7 | l7
        ·
         obtain rfl : n = 3468 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p22 p22 rfl
        ·
         obtain rfl : n = 3469 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p5 p12 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3471 with r6 | l6
       ·
        obtain rfl : n = 3470 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p11 p16 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3472 with r7 | l7
        ·
         obtain rfl : n = 3471 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p7 p29 rfl
        ·
         obtain rfl : n = 3472 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p17 p26 rfl
     ·
      rcases Nat.lt_or_ge n 3476 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3474 with r6 | l6
       ·
        obtain rfl : n = 3473 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p4 p21 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3475 with r7 | l7
        ·
         obtain rfl : n = 3474 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p7 p11 p28 rfl
        ·
         obtain rfl : n = 3475 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p15 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3477 with r6 | l6
       ·
        obtain rfl : n = 3476 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 3478 with r7 | l7
        ·
         obtain rfl : n = 3477 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p13 p27 rfl
        ·
         obtain rfl : n = 3478 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p1 p1 p20 p24 rfl

private lemma range_2 (n : ℕ) (l0 : 3479 ≤ n) (r0 : n < 3575) : Target n := by
  rcases Nat.lt_or_ge n 3527 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 3503 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3491 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3485 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3482 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3480 with r6 | l6
       ·
        obtain rfl : n = 3479 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p3 p7 p7 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3481 with r7 | l7
        ·
         obtain rfl : n = 3480 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p15 p27 rfl
        ·
         obtain rfl : n = 3481 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p13 p18 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3483 with r6 | l6
       ·
        obtain rfl : n = 3482 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p7 p8 p9 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3484 with r7 | l7
        ·
         obtain rfl : n = 3483 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p20 p24 rfl
        ·
         obtain rfl : n = 3484 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p3 p22 p22 rfl
     ·
      rcases Nat.lt_or_ge n 3488 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3486 with r6 | l6
       ·
        obtain rfl : n = 3485 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3487 with r7 | l7
        ·
         obtain rfl : n = 3486 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p7 p19 p24 rfl
        ·
         obtain rfl : n = 3487 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p9 p10 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3489 with r6 | l6
       ·
        obtain rfl : n = 3488 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p15 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3490 with r7 | l7
        ·
         obtain rfl : n = 3489 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p13 p18 p23 rfl
        ·
         obtain rfl : n = 3490 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p7 p17 p19 p19 rfl
    ·
     rcases Nat.lt_or_ge n 3497 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3494 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3492 with r6 | l6
       ·
        obtain rfl : n = 3491 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p3 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3493 with r7 | l7
        ·
         obtain rfl : n = 3492 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p5 p12 p28 rfl
        ·
         obtain rfl : n = 3493 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p8 p11 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3495 with r6 | l6
       ·
        obtain rfl : n = 3494 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p16 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3496 with r7 | l7
        ·
         obtain rfl : n = 3495 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p17 p26 rfl
        ·
         obtain rfl : n = 3496 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p6 p12 p28 rfl
     ·
      rcases Nat.lt_or_ge n 3500 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3498 with r6 | l6
       ·
        obtain rfl : n = 3497 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p5 p7 p16 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3499 with r7 | l7
        ·
         obtain rfl : n = 3498 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p6 p8 p29 rfl
        ·
         obtain rfl : n = 3499 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p3 p20 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3501 with r6 | l6
       ·
        obtain rfl : n = 3500 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p12 p21 p21 rfl
       ·
        rcases Nat.lt_or_ge n 3502 with r7 | l7
        ·
         obtain rfl : n = 3501 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p8 p11 p28 rfl
        ·
         obtain rfl : n = 3502 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p5 p9 p29 rfl
   ·
    rcases Nat.lt_or_ge n 3515 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3509 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3506 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3504 with r6 | l6
       ·
        obtain rfl : n = 3503 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p4 p15 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3505 with r7 | l7
        ·
         obtain rfl : n = 3504 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p2 p30 rfl
        ·
         obtain rfl : n = 3505 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p6 p6 p7 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3507 with r6 | l6
       ·
        obtain rfl : n = 3506 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3508 with r7 | l7
        ·
         obtain rfl : n = 3507 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p18 p25 rfl
        ·
         obtain rfl : n = 3508 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p12 p21 p21 rfl
     ·
      rcases Nat.lt_or_ge n 3512 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3510 with r6 | l6
       ·
        obtain rfl : n = 3509 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p2 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3511 with r7 | l7
        ·
         obtain rfl : n = 3510 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p13 p28 rfl
        ·
         obtain rfl : n = 3511 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p11 p18 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3513 with r6 | l6
       ·
        obtain rfl : n = 3512 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p3 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3514 with r7 | l7
        ·
         obtain rfl : n = 3513 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p10 p29 rfl
        ·
         obtain rfl : n = 3514 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p4 p20 p24 rfl
    ·
     rcases Nat.lt_or_ge n 3521 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3518 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3516 with r6 | l6
       ·
        obtain rfl : n = 3515 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p2 p13 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3517 with r7 | l7
        ·
         obtain rfl : n = 3516 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p8 p11 p28 rfl
        ·
         obtain rfl : n = 3517 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p3 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3519 with r6 | l6
       ·
        obtain rfl : n = 3518 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p10 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3520 with r7 | l7
        ·
         obtain rfl : n = 3519 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p18 p22 rfl
        ·
         obtain rfl : n = 3520 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p14 p20 p21 rfl
     ·
      rcases Nat.lt_or_ge n 3524 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3522 with r6 | l6
       ·
        obtain rfl : n = 3521 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p5 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 3523 with r7 | l7
        ·
         obtain rfl : n = 3522 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p21 p23 rfl
        ·
         obtain rfl : n = 3523 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p13 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3525 with r6 | l6
       ·
        obtain rfl : n = 3524 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p16 p16 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3526 with r7 | l7
        ·
         obtain rfl : n = 3525 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p3 p30 rfl
        ·
         obtain rfl : n = 3526 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p2 p3 p10 p29 rfl
  ·
   rcases Nat.lt_or_ge n 3551 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3539 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3533 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3530 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3528 with r6 | l6
       ·
        obtain rfl : n = 3527 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p1 p1 p4 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3529 with r7 | l7
        ·
         obtain rfl : n = 3528 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p20 p24 rfl
        ·
         obtain rfl : n = 3529 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p9 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3531 with r6 | l6
       ·
        obtain rfl : n = 3530 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p6 p21 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3532 with r7 | l7
        ·
         obtain rfl : n = 3531 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p13 p28 rfl
        ·
         obtain rfl : n = 3532 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p4 p30 rfl
     ·
      rcases Nat.lt_or_ge n 3536 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3534 with r6 | l6
       ·
        obtain rfl : n = 3533 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p3 p3 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3535 with r7 | l7
        ·
         obtain rfl : n = 3534 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p12 p28 rfl
        ·
         obtain rfl : n = 3535 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p14 p20 p21 rfl
      ·
       rcases Nat.lt_or_ge n 3537 with r6 | l6
       ·
        obtain rfl : n = 3536 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p15 p15 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3538 with r7 | l7
        ·
         obtain rfl : n = 3537 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p19 p24 rfl
        ·
         obtain rfl : n = 3538 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p4 p13 p28 rfl
    ·
     rcases Nat.lt_or_ge n 3545 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3542 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3540 with r6 | l6
       ·
        obtain rfl : n = 3539 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p1 p1 p19 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3541 with r7 | l7
        ·
         obtain rfl : n = 3540 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p4 p30 rfl
        ·
         obtain rfl : n = 3541 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p10 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3543 with r6 | l6
       ·
        obtain rfl : n = 3542 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p7 p12 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3544 with r7 | l7
        ·
         obtain rfl : n = 3543 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p7 p7 p29 rfl
        ·
         obtain rfl : n = 3544 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p19 p25 rfl
     ·
      rcases Nat.lt_or_ge n 3548 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3546 with r6 | l6
       ·
        obtain rfl : n = 3545 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p12 p16 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3547 with r7 | l7
        ·
         obtain rfl : n = 3546 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p20 p23 rfl
        ·
         obtain rfl : n = 3547 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p9 p11 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3549 with r6 | l6
       ·
        obtain rfl : n = 3548 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p16 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3550 with r7 | l7
        ·
         obtain rfl : n = 3549 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p5 p30 rfl
        ·
         obtain rfl : n = 3550 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p8 p8 p15 p26 rfl
   ·
    rcases Nat.lt_or_ge n 3563 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3557 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3554 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3552 with r6 | l6
       ·
        obtain rfl : n = 3551 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p4 p5 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3553 with r7 | l7
        ·
         obtain rfl : n = 3552 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p19 p25 rfl
        ·
         obtain rfl : n = 3553 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p13 p17 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3555 with r6 | l6
       ·
        obtain rfl : n = 3554 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p5 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3556 with r7 | l7
        ·
         obtain rfl : n = 3555 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p4 p30 rfl
        ·
         obtain rfl : n = 3556 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p17 p18 p21 rfl
     ·
      rcases Nat.lt_or_ge n 3560 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3558 with r6 | l6
       ·
        obtain rfl : n = 3557 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p8 p18 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3559 with r7 | l7
        ·
         obtain rfl : n = 3558 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p17 p23 rfl
        ·
         obtain rfl : n = 3559 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p15 p15 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3561 with r6 | l6
       ·
        obtain rfl : n = 3560 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p13 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3562 with r7 | l7
        ·
         obtain rfl : n = 3561 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p13 p17 p24 rfl
        ·
         obtain rfl : n = 3562 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p3 p5 p30 rfl
    ·
     rcases Nat.lt_or_ge n 3569 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3566 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3564 with r6 | l6
       ·
        obtain rfl : n = 3563 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p5 p10 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3565 with r7 | l7
        ·
         obtain rfl : n = 3564 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p17 p18 p21 rfl
        ·
         obtain rfl : n = 3565 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p6 p8 p11 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3567 with r6 | l6
       ·
        obtain rfl : n = 3566 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p15 p17 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3568 with r7 | l7
        ·
         obtain rfl : n = 3567 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p19 p25 rfl
        ·
         obtain rfl : n = 3568 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p5 p13 p28 rfl
     ·
      rcases Nat.lt_or_ge n 3572 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3570 with r6 | l6
       ·
        obtain rfl : n = 3569 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3571 with r7 | l7
        ·
         obtain rfl : n = 3570 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p5 p30 rfl
        ·
         obtain rfl : n = 3571 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p16 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3573 with r6 | l6
       ·
        obtain rfl : n = 3572 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p8 p18 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3574 with r7 | l7
        ·
         obtain rfl : n = 3573 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p11 p29 rfl
        ·
         obtain rfl : n = 3574 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p5 p6 p9 p29 rfl

private lemma range_3 (n : ℕ) (l0 : 3575 ≤ n) (r0 : n < 3671) : Target n := by
  rcases Nat.lt_or_ge n 3623 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 3599 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3587 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3581 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3578 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3576 with r6 | l6
       ·
        obtain rfl : n = 3575 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p3 p4 p19 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3577 with r7 | l7
        ·
         obtain rfl : n = 3576 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p6 p30 rfl
        ·
         obtain rfl : n = 3577 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p5 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3579 with r6 | l6
       ·
        obtain rfl : n = 3578 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p11 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3580 with r7 | l7
        ·
         obtain rfl : n = 3579 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p17 p18 p21 rfl
        ·
         obtain rfl : n = 3580 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p8 p15 p16 p23 rfl
     ·
      rcases Nat.lt_or_ge n 3584 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3582 with r6 | l6
       ·
        obtain rfl : n = 3581 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p6 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3583 with r7 | l7
        ·
         obtain rfl : n = 3582 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p17 p26 rfl
        ·
         obtain rfl : n = 3583 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p5 p13 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3585 with r6 | l6
       ·
        obtain rfl : n = 3584 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p16 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3586 with r7 | l7
        ·
         obtain rfl : n = 3585 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p4 p5 p30 rfl
        ·
         obtain rfl : n = 3586 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p3 p11 p29 rfl
    ·
     rcases Nat.lt_or_ge n 3593 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3590 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3588 with r6 | l6
       ·
        obtain rfl : n = 3587 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p6 p13 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3589 with r7 | l7
        ·
         obtain rfl : n = 3588 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p12 p13 p17 p22 rfl
        ·
         obtain rfl : n = 3589 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p6 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3591 with r6 | l6
       ·
        obtain rfl : n = 3590 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p10 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3592 with r7 | l7
        ·
         obtain rfl : n = 3591 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p21 p21 rfl
        ·
         obtain rfl : n = 3592 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p11 p17 p25 rfl
     ·
      rcases Nat.lt_or_ge n 3596 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3594 with r6 | l6
       ·
        obtain rfl : n = 3593 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3595 with r7 | l7
        ·
         obtain rfl : n = 3594 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p18 p24 rfl
        ·
         obtain rfl : n = 3595 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p6 p13 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3597 with r6 | l6
       ·
        obtain rfl : n = 3596 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p11 p15 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3598 with r7 | l7
        ·
         obtain rfl : n = 3597 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p6 p30 rfl
        ·
         obtain rfl : n = 3598 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p10 p19 p24 rfl
   ·
    rcases Nat.lt_or_ge n 3611 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3605 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3602 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3600 with r6 | l6
       ·
        obtain rfl : n = 3599 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p1 p1 p18 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3601 with r7 | l7
        ·
         obtain rfl : n = 3600 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p11 p17 p25 rfl
        ·
         obtain rfl : n = 3601 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p11 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3603 with r6 | l6
       ·
        obtain rfl : n = 3602 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p14 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3604 with r7 | l7
        ·
         obtain rfl : n = 3603 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p18 p25 rfl
        ·
         obtain rfl : n = 3604 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p18 p26 rfl
     ·
      rcases Nat.lt_or_ge n 3608 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3606 with r6 | l6
       ·
        obtain rfl : n = 3605 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p7 p17 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3607 with r7 | l7
        ·
         obtain rfl : n = 3606 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p20 p23 rfl
        ·
         obtain rfl : n = 3607 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p14 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3609 with r6 | l6
       ·
        obtain rfl : n = 3608 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p10 p11 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3610 with r7 | l7
        ·
         obtain rfl : n = 3609 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p9 p29 rfl
        ·
         obtain rfl : n = 3610 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p8 p21 p23 rfl
    ·
     rcases Nat.lt_or_ge n 3617 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3614 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3612 with r6 | l6
       ·
        obtain rfl : n = 3611 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p9 p18 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3613 with r7 | l7
        ·
         obtain rfl : n = 3612 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p18 p26 rfl
        ·
         obtain rfl : n = 3613 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p17 p17 p22 rfl
      ·
       rcases Nat.lt_or_ge n 3615 with r6 | l6
       ·
        obtain rfl : n = 3614 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p7 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3616 with r7 | l7
        ·
         obtain rfl : n = 3615 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p14 p28 rfl
        ·
         obtain rfl : n = 3616 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p6 p19 p25 rfl
     ·
      rcases Nat.lt_or_ge n 3620 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3618 with r6 | l6
       ·
        obtain rfl : n = 3617 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p8 p9 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3619 with r7 | l7
        ·
         obtain rfl : n = 3618 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p11 p15 p26 rfl
        ·
         obtain rfl : n = 3619 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p7 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3621 with r6 | l6
       ·
        obtain rfl : n = 3620 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 3622 with r7 | l7
        ·
         obtain rfl : n = 3621 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p16 p27 rfl
        ·
         obtain rfl : n = 3622 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p4 p4 p16 p27 rfl
  ·
   rcases Nat.lt_or_ge n 3647 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3635 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3629 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3626 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3624 with r6 | l6
       ·
        obtain rfl : n = 3623 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p2 p5 p11 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3625 with r7 | l7
        ·
         obtain rfl : n = 3624 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p17 p26 rfl
        ·
         obtain rfl : n = 3625 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p7 p13 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3627 with r6 | l6
       ·
        obtain rfl : n = 3626 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p6 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3628 with r7 | l7
        ·
         obtain rfl : n = 3627 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p7 p30 rfl
        ·
         obtain rfl : n = 3628 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p7 p10 p29 rfl
     ·
      rcases Nat.lt_or_ge n 3632 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3630 with r6 | l6
       ·
        obtain rfl : n = 3629 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p15 p20 p21 rfl
       ·
        rcases Nat.lt_or_ge n 3631 with r7 | l7
        ·
         obtain rfl : n = 3630 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p14 p28 rfl
        ·
         obtain rfl : n = 3631 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p5 p11 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3633 with r6 | l6
       ·
        obtain rfl : n = 3632 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p15 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3634 with r7 | l7
        ·
         obtain rfl : n = 3633 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p7 p13 p28 rfl
        ·
         obtain rfl : n = 3634 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p1 p1 p22 p23 rfl
    ·
     rcases Nat.lt_or_ge n 3641 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3638 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3636 with r6 | l6
       ·
        obtain rfl : n = 3635 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p8 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3637 with r7 | l7
        ·
         obtain rfl : n = 3636 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p16 p25 rfl
        ·
         obtain rfl : n = 3637 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p15 p20 p21 rfl
      ·
       rcases Nat.lt_or_ge n 3639 with r6 | l6
       ·
        obtain rfl : n = 3638 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p14 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3640 with r7 | l7
        ·
         obtain rfl : n = 3639 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p22 p23 rfl
        ·
         obtain rfl : n = 3640 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p8 p15 p27 rfl
     ·
      rcases Nat.lt_or_ge n 3644 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3642 with r6 | l6
       ·
        obtain rfl : n = 3641 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p6 p9 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3643 with r7 | l7
        ·
         obtain rfl : n = 3642 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p7 p30 rfl
        ·
         obtain rfl : n = 3643 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p8 p20 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3645 with r6 | l6
       ·
        obtain rfl : n = 3644 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p13 p16 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3646 with r7 | l7
        ·
         obtain rfl : n = 3645 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p17 p24 rfl
        ·
         obtain rfl : n = 3646 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p4 p5 p11 p29 rfl
   ·
    rcases Nat.lt_or_ge n 3659 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3653 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3650 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3648 with r6 | l6
       ·
        obtain rfl : n = 3647 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p3 p22 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3649 with r7 | l7
        ·
         obtain rfl : n = 3648 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p16 p27 rfl
        ·
         obtain rfl : n = 3649 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p21 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3651 with r6 | l6
       ·
        obtain rfl : n = 3650 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p11 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3652 with r7 | l7
        ·
         obtain rfl : n = 3651 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p7 p10 p29 rfl
        ·
         obtain rfl : n = 3652 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p14 p28 rfl
     ·
      rcases Nat.lt_or_ge n 3656 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3654 with r6 | l6
       ·
        obtain rfl : n = 3653 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p6 p6 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3655 with r7 | l7
        ·
         obtain rfl : n = 3654 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p21 p24 rfl
        ·
         obtain rfl : n = 3655 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p3 p22 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3657 with r6 | l6
       ·
        obtain rfl : n = 3656 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p8 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3658 with r7 | l7
        ·
         obtain rfl : n = 3657 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p18 p26 rfl
        ·
         obtain rfl : n = 3658 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p11 p19 p24 rfl
    ·
     rcases Nat.lt_or_ge n 3665 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3662 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3660 with r6 | l6
       ·
        obtain rfl : n = 3659 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p19 p19 p19 rfl
       ·
        rcases Nat.lt_or_ge n 3661 with r7 | l7
        ·
         obtain rfl : n = 3660 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p14 p28 rfl
        ·
         obtain rfl : n = 3661 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p8 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3663 with r6 | l6
       ·
        obtain rfl : n = 3662 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p21 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3664 with r7 | l7
        ·
         obtain rfl : n = 3663 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p9 p29 rfl
        ·
         obtain rfl : n = 3664 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p7 p30 rfl
     ·
      rcases Nat.lt_or_ge n 3668 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3666 with r6 | l6
       ·
        obtain rfl : n = 3665 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p4 p7 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3667 with r7 | l7
        ·
         obtain rfl : n = 3666 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p19 p22 rfl
        ·
         obtain rfl : n = 3667 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p8 p13 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3669 with r6 | l6
       ·
        obtain rfl : n = 3668 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p11 p11 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3670 with r7 | l7
        ·
         obtain rfl : n = 3669 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p8 p30 rfl
        ·
         obtain rfl : n = 3670 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p2 p8 p10 p29 rfl

private lemma range_4 (n : ℕ) (l0 : 3671 ≤ n) (r0 : n < 3767) : Target n := by
  rcases Nat.lt_or_ge n 3719 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 3695 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3683 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3677 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3674 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3672 with r6 | l6
       ·
        obtain rfl : n = 3671 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p3 p9 p9 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3673 with r7 | l7
        ·
         obtain rfl : n = 3672 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p7 p30 rfl
        ·
         obtain rfl : n = 3673 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p6 p11 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3675 with r6 | l6
       ·
        obtain rfl : n = 3674 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 3676 with r7 | l7
        ·
         obtain rfl : n = 3675 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p17 p25 rfl
        ·
         obtain rfl : n = 3676 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p6 p18 p26 rfl
     ·
      rcases Nat.lt_or_ge n 3680 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3678 with r6 | l6
       ·
        obtain rfl : n = 3677 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p4 p21 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3679 with r7 | l7
        ·
         obtain rfl : n = 3678 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p17 p26 rfl
        ·
         obtain rfl : n = 3679 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p14 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3681 with r6 | l6
       ·
        obtain rfl : n = 3680 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p5 p8 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3682 with r7 | l7
        ·
         obtain rfl : n = 3681 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p13 p27 rfl
        ·
         obtain rfl : n = 3682 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p9 p22 p22 rfl
    ·
     rcases Nat.lt_or_ge n 3689 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3686 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3684 with r6 | l6
       ·
        obtain rfl : n = 3683 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p14 p21 p21 rfl
       ·
        rcases Nat.lt_or_ge n 3685 with r7 | l7
        ·
         obtain rfl : n = 3684 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p8 p30 rfl
        ·
         obtain rfl : n = 3685 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p13 p18 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3687 with r6 | l6
       ·
        obtain rfl : n = 3686 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p16 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3688 with r7 | l7
        ·
         obtain rfl : n = 3687 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p14 p28 rfl
        ·
         obtain rfl : n = 3688 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p7 p11 p29 rfl
     ·
      rcases Nat.lt_or_ge n 3692 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3690 with r6 | l6
       ·
        obtain rfl : n = 3689 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3691 with r7 | l7
        ·
         obtain rfl : n = 3690 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p14 p27 rfl
        ·
         obtain rfl : n = 3691 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p20 p25 rfl
      ·
       rcases Nat.lt_or_ge n 3693 with r6 | l6
       ·
        obtain rfl : n = 3692 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p8 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3694 with r7 | l7
        ·
         obtain rfl : n = 3693 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p13 p18 p24 rfl
        ·
         obtain rfl : n = 3694 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p3 p7 p16 p27 rfl
   ·
    rcases Nat.lt_or_ge n 3707 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3701 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3698 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3696 with r6 | l6
       ·
        obtain rfl : n = 3695 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p5 p6 p11 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3697 with r7 | l7
        ·
         obtain rfl : n = 3696 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p20 p25 rfl
        ·
         obtain rfl : n = 3697 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p9 p20 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3699 with r6 | l6
       ·
        obtain rfl : n = 3698 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p11 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3700 with r7 | l7
        ·
         obtain rfl : n = 3699 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p21 p24 rfl
        ·
         obtain rfl : n = 3700 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p4 p21 p24 rfl
     ·
      rcases Nat.lt_or_ge n 3704 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3702 with r6 | l6
       ·
        obtain rfl : n = 3701 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p1 p1 p17 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3703 with r7 | l7
        ·
         obtain rfl : n = 3702 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p6 p14 p28 rfl
        ·
         obtain rfl : n = 3703 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p17 p19 p21 rfl
      ·
       rcases Nat.lt_or_ge n 3705 with r6 | l6
       ·
        obtain rfl : n = 3704 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p20 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3706 with r7 | l7
        ·
         obtain rfl : n = 3705 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p8 p13 p17 p24 rfl
        ·
         obtain rfl : n = 3706 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p2 p17 p27 rfl
    ·
     rcases Nat.lt_or_ge n 3713 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3710 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3708 with r6 | l6
       ·
        obtain rfl : n = 3707 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p5 p21 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3709 with r7 | l7
        ·
         obtain rfl : n = 3708 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p13 p18 p24 rfl
        ·
         obtain rfl : n = 3709 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p14 p20 p22 rfl
      ·
       rcases Nat.lt_or_ge n 3711 with r6 | l6
       ·
        obtain rfl : n = 3710 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p9 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3712 with r7 | l7
        ·
         obtain rfl : n = 3711 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p22 p23 rfl
        ·
         obtain rfl : n = 3712 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p3 p20 p25 rfl
     ·
      rcases Nat.lt_or_ge n 3716 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3714 with r6 | l6
       ·
        obtain rfl : n = 3713 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p11 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3715 with r7 | l7
        ·
         obtain rfl : n = 3714 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p17 p27 rfl
        ·
         obtain rfl : n = 3715 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p9 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3717 with r6 | l6
       ·
        obtain rfl : n = 3716 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p7 p11 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3718 with r7 | l7
        ·
         obtain rfl : n = 3717 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p14 p28 rfl
        ·
         obtain rfl : n = 3718 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p7 p10 p11 p28 rfl
  ·
   rcases Nat.lt_or_ge n 3743 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3731 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3725 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3722 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3720 with r6 | l6
       ·
        obtain rfl : n = 3719 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p1 p1 p15 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3721 with r7 | l7
        ·
         obtain rfl : n = 3720 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p19 p23 rfl
        ·
         obtain rfl : n = 3721 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p9 p13 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3723 with r6 | l6
       ·
        obtain rfl : n = 3722 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p14 p14 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3724 with r7 | l7
        ·
         obtain rfl : n = 3723 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p9 p30 rfl
        ·
         obtain rfl : n = 3724 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p15 p28 rfl
     ·
      rcases Nat.lt_or_ge n 3728 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3726 with r6 | l6
       ·
        obtain rfl : n = 3725 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p16 p20 p21 rfl
       ·
        rcases Nat.lt_or_ge n 3727 with r7 | l7
        ·
         obtain rfl : n = 3726 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p21 p24 rfl
        ·
         obtain rfl : n = 3727 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p4 p20 p25 rfl
      ·
       rcases Nat.lt_or_ge n 3729 with r6 | l6
       ·
        obtain rfl : n = 3728 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p16 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3730 with r7 | l7
        ·
         obtain rfl : n = 3729 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p17 p27 rfl
        ·
         obtain rfl : n = 3730 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p8 p11 p29 rfl
    ·
     rcases Nat.lt_or_ge n 3737 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3734 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3732 with r6 | l6
       ·
        obtain rfl : n = 3731 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p3 p9 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3733 with r7 | l7
        ·
         obtain rfl : n = 3732 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p15 p28 rfl
        ·
         obtain rfl : n = 3733 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p8 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3735 with r6 | l6
       ·
        obtain rfl : n = 3734 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p6 p21 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3736 with r7 | l7
        ·
         obtain rfl : n = 3735 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p22 p22 rfl
        ·
         obtain rfl : n = 3736 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p8 p16 p27 rfl
     ·
      rcases Nat.lt_or_ge n 3740 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3738 with r6 | l6
       ·
        obtain rfl : n = 3737 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p4 p17 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3739 with r7 | l7
        ·
         obtain rfl : n = 3738 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p9 p30 rfl
        ·
         obtain rfl : n = 3739 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p10 p17 p26 rfl
      ·
       rcases Nat.lt_or_ge n 3741 with r6 | l6
       ·
        obtain rfl : n = 3740 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p3 p15 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3742 with r7 | l7
        ·
         obtain rfl : n = 3741 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p20 p25 rfl
        ·
         obtain rfl : n = 3742 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p4 p4 p20 p25 rfl
   ·
    rcases Nat.lt_or_ge n 3755 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3749 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3746 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3744 with r6 | l6
       ·
        obtain rfl : n = 3743 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p3 p10 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 3745 with r7 | l7
        ·
         obtain rfl : n = 3744 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p9 p13 p28 rfl
        ·
         obtain rfl : n = 3745 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p17 p18 p22 rfl
      ·
       rcases Nat.lt_or_ge n 3747 with r6 | l6
       ·
        obtain rfl : n = 3746 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p19 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3748 with r7 | l7
        ·
         obtain rfl : n = 3747 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p13 p29 rfl
        ·
         obtain rfl : n = 3748 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p16 p20 p21 rfl
     ·
      rcases Nat.lt_or_ge n 3752 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3750 with r6 | l6
       ·
        obtain rfl : n = 3749 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p22 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3751 with r7 | l7
        ·
         obtain rfl : n = 3750 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p19 p25 rfl
        ·
         obtain rfl : n = 3751 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p19 p26 rfl
      ·
       rcases Nat.lt_or_ge n 3753 with r6 | l6
       ·
        obtain rfl : n = 3752 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p13 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3754 with r7 | l7
        ·
         obtain rfl : n = 3753 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p17 p18 p22 rfl
        ·
         obtain rfl : n = 3754 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p8 p8 p21 p23 rfl
    ·
     rcases Nat.lt_or_ge n 3761 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3758 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3756 with r6 | l6
       ·
        obtain rfl : n = 3755 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p4 p15 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3757 with r7 | l7
        ·
         obtain rfl : n = 3756 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p18 p26 rfl
        ·
         obtain rfl : n = 3757 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p7 p22 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3759 with r6 | l6
       ·
        obtain rfl : n = 3758 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p9 p19 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3760 with r7 | l7
        ·
         obtain rfl : n = 3759 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p19 p26 rfl
        ·
         obtain rfl : n = 3760 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p3 p13 p29 rfl
     ·
      rcases Nat.lt_or_ge n 3764 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3762 with r6 | l6
       ·
        obtain rfl : n = 3761 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p4 p9 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3763 with r7 | l7
        ·
         obtain rfl : n = 3762 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p17 p24 rfl
        ·
         obtain rfl : n = 3763 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p6 p6 p7 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3765 with r6 | l6
       ·
        obtain rfl : n = 3764 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p21 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3766 with r7 | l7
        ·
         obtain rfl : n = 3765 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p14 p19 p23 rfl
        ·
         obtain rfl : n = 3766 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p2 p13 p17 p25 rfl

private lemma range_5 (n : ℕ) (l0 : 3767 ≤ n) (r0 : n < 3863) : Target n := by
  rcases Nat.lt_or_ge n 3815 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 3791 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3779 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3773 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3770 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3768 with r6 | l6
       ·
        obtain rfl : n = 3767 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p3 p3 p19 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3769 with r7 | l7
        ·
         obtain rfl : n = 3768 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p20 p25 rfl
        ·
         obtain rfl : n = 3769 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p5 p15 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3771 with r6 | l6
       ·
        obtain rfl : n = 3770 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p15 p17 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3772 with r7 | l7
        ·
         obtain rfl : n = 3771 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p10 p30 rfl
        ·
         obtain rfl : n = 3772 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p13 p13 p27 rfl
     ·
      rcases Nat.lt_or_ge n 3776 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3774 with r6 | l6
       ·
        obtain rfl : n = 3773 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p12 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3775 with r7 | l7
        ·
         obtain rfl : n = 3774 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p19 p26 rfl
        ·
         obtain rfl : n = 3775 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p13 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3777 with r6 | l6
       ·
        obtain rfl : n = 3776 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p10 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3778 with r7 | l7
        ·
         obtain rfl : n = 3777 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p21 p23 rfl
        ·
         obtain rfl : n = 3778 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p6 p17 p27 rfl
    ·
     rcases Nat.lt_or_ge n 3785 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3782 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3780 with r6 | l6
       ·
        obtain rfl : n = 3779 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p7 p8 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3781 with r7 | l7
        ·
         obtain rfl : n = 3780 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p20 p23 rfl
        ·
         obtain rfl : n = 3781 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p12 p14 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3783 with r6 | l6
       ·
        obtain rfl : n = 3782 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p16 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3784 with r7 | l7
        ·
         obtain rfl : n = 3783 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p4 p13 p29 rfl
        ·
         obtain rfl : n = 3784 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p3 p10 p30 rfl
     ·
      rcases Nat.lt_or_ge n 3788 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3786 with r6 | l6
       ·
        obtain rfl : n = 3785 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p10 p10 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3787 with r7 | l7
        ·
         obtain rfl : n = 3786 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p16 p18 p23 rfl
        ·
         obtain rfl : n = 3787 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p9 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3789 with r6 | l6
       ·
        obtain rfl : n = 3788 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p13 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3790 with r7 | l7
        ·
         obtain rfl : n = 3789 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p13 p17 p25 rfl
        ·
         obtain rfl : n = 3790 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p3 p9 p16 p27 rfl
   ·
    rcases Nat.lt_or_ge n 3803 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3797 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3794 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3792 with r6 | l6
       ·
        obtain rfl : n = 3791 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p8 p22 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3793 with r7 | l7
        ·
         obtain rfl : n = 3792 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p2 p31 rfl
        ·
         obtain rfl : n = 3793 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p10 p10 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3795 with r6 | l6
       ·
        obtain rfl : n = 3794 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p16 p18 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3796 with r7 | l7
        ·
         obtain rfl : n = 3795 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p22 p22 rfl
        ·
         obtain rfl : n = 3796 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p19 p26 rfl
     ·
      rcases Nat.lt_or_ge n 3800 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3798 with r6 | l6
       ·
        obtain rfl : n = 3797 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p2 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3799 with r7 | l7
        ·
         obtain rfl : n = 3798 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p4 p13 p29 rfl
        ·
         obtain rfl : n = 3799 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p10 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3801 with r6 | l6
       ·
        obtain rfl : n = 3800 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p3 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3802 with r7 | l7
        ·
         obtain rfl : n = 3801 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p6 p17 p27 rfl
        ·
         obtain rfl : n = 3802 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p6 p8 p11 p29 rfl
    ·
     rcases Nat.lt_or_ge n 3809 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3806 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3804 with r6 | l6
       ·
        obtain rfl : n = 3803 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p11 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 3805 with r7 | l7
        ·
         obtain rfl : n = 3804 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p19 p26 rfl
        ·
         obtain rfl : n = 3805 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p23 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3807 with r6 | l6
       ·
        obtain rfl : n = 3806 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p20 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3808 with r7 | l7
        ·
         obtain rfl : n = 3807 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p15 p27 rfl
        ·
         obtain rfl : n = 3808 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p15 p21 p21 rfl
     ·
      rcases Nat.lt_or_ge n 3812 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3810 with r6 | l6
       ·
        obtain rfl : n = 3809 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p16 p18 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3811 with r7 | l7
        ·
         obtain rfl : n = 3810 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p23 p23 rfl
        ·
         obtain rfl : n = 3811 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p10 p19 p25 rfl
      ·
       rcases Nat.lt_or_ge n 3813 with r6 | l6
       ·
        obtain rfl : n = 3812 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p9 p11 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3814 with r7 | l7
        ·
         obtain rfl : n = 3813 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p3 p31 rfl
        ·
         obtain rfl : n = 3814 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p3 p7 p20 p25 rfl
  ·
   rcases Nat.lt_or_ge n 3839 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3827 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3821 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3818 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3816 with r6 | l6
       ·
        obtain rfl : n = 3815 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p1 p1 p4 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3817 with r7 | l7
        ·
         obtain rfl : n = 3816 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p17 p27 rfl
        ·
         obtain rfl : n = 3817 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p13 p13 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3819 with r6 | l6
       ·
        obtain rfl : n = 3818 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3820 with r7 | l7
        ·
         obtain rfl : n = 3819 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p10 p19 p25 rfl
        ·
         obtain rfl : n = 3820 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p4 p31 rfl
     ·
      rcases Nat.lt_or_ge n 3824 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3822 with r6 | l6
       ·
        obtain rfl : n = 3821 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p5 p10 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3823 with r7 | l7
        ·
         obtain rfl : n = 3822 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p4 p10 p30 rfl
        ·
         obtain rfl : n = 3823 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p19 p26 rfl
      ·
       rcases Nat.lt_or_ge n 3825 with r6 | l6
       ·
        obtain rfl : n = 3824 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p13 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3826 with r7 | l7
        ·
         obtain rfl : n = 3825 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p9 p30 rfl
        ·
         obtain rfl : n = 3826 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p3 p23 p23 rfl
    ·
     rcases Nat.lt_or_ge n 3833 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3830 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3828 with r6 | l6
       ·
        obtain rfl : n = 3827 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p5 p9 p16 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3829 with r7 | l7
        ·
         obtain rfl : n = 3828 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p4 p31 rfl
        ·
         obtain rfl : n = 3829 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p5 p10 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3831 with r6 | l6
       ·
        obtain rfl : n = 3830 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p11 p15 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3832 with r7 | l7
        ·
         obtain rfl : n = 3831 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p11 p30 rfl
        ·
         obtain rfl : n = 3832 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p13 p19 p24 rfl
     ·
      rcases Nat.lt_or_ge n 3836 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3834 with r6 | l6
       ·
        obtain rfl : n = 3833 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p1 p1 p18 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3835 with r7 | l7
        ·
         obtain rfl : n = 3834 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p15 p28 rfl
        ·
         obtain rfl : n = 3835 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p18 p19 p21 rfl
      ·
       rcases Nat.lt_or_ge n 3837 with r6 | l6
       ·
        obtain rfl : n = 3836 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p11 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3838 with r7 | l7
        ·
         obtain rfl : n = 3837 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p5 p31 rfl
        ·
         obtain rfl : n = 3838 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p1 p1 p22 p24 rfl
   ·
    rcases Nat.lt_or_ge n 3851 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3845 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3842 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3840 with r6 | l6
       ·
        obtain rfl : n = 3839 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p1 p1 p14 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3841 with r7 | l7
        ·
         obtain rfl : n = 3840 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p13 p19 p24 rfl
        ·
         obtain rfl : n = 3841 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p4 p23 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3843 with r6 | l6
       ·
        obtain rfl : n = 3842 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p5 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3844 with r7 | l7
        ·
         obtain rfl : n = 3843 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p22 p24 rfl
        ·
         obtain rfl : n = 3844 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p14 p29 rfl
     ·
      rcases Nat.lt_or_ge n 3848 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3846 with r6 | l6
       ·
        obtain rfl : n = 3845 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p22 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3847 with r7 | l7
        ·
         obtain rfl : n = 3846 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p18 p27 rfl
        ·
         obtain rfl : n = 3847 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p14 p15 p26 rfl
      ·
       rcases Nat.lt_or_ge n 3849 with r6 | l6
       ·
        obtain rfl : n = 3848 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p10 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3850 with r7 | l7
        ·
         obtain rfl : n = 3849 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p11 p21 p23 rfl
        ·
         obtain rfl : n = 3850 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p3 p5 p31 rfl
    ·
     rcases Nat.lt_or_ge n 3857 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3854 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3852 with r6 | l6
       ·
        obtain rfl : n = 3851 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p3 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3853 with r7 | l7
        ·
         obtain rfl : n = 3852 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p14 p29 rfl
        ·
         obtain rfl : n = 3853 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p9 p22 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3855 with r6 | l6
       ·
        obtain rfl : n = 3854 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p3 p18 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3856 with r7 | l7
        ·
         obtain rfl : n = 3855 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p23 p23 rfl
        ·
         obtain rfl : n = 3856 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p6 p10 p30 rfl
     ·
      rcases Nat.lt_or_ge n 3860 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3858 with r6 | l6
       ·
        obtain rfl : n = 3857 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p7 p15 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3859 with r7 | l7
        ·
         obtain rfl : n = 3858 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p17 p27 rfl
        ·
         obtain rfl : n = 3859 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p11 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3861 with r6 | l6
       ·
        obtain rfl : n = 3860 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p21 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3862 with r7 | l7
        ·
         obtain rfl : n = 3861 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p18 p27 rfl
        ·
         obtain rfl : n = 3862 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p1 p1 p21 p25 rfl

private lemma range_6 (n : ℕ) (l0 : 3863 ≤ n) (r0 : n < 3959) : Target n := by
  rcases Nat.lt_or_ge n 3911 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 3887 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3875 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3869 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3866 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3864 with r6 | l6
       ·
        obtain rfl : n = 3863 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p3 p5 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3865 with r7 | l7
        ·
         obtain rfl : n = 3864 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p6 p31 rfl
        ·
         obtain rfl : n = 3865 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p5 p31 rfl
      ·
       rcases Nat.lt_or_ge n 3867 with r6 | l6
       ·
        obtain rfl : n = 3866 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3868 with r7 | l7
        ·
         obtain rfl : n = 3867 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p21 p25 rfl
        ·
         obtain rfl : n = 3868 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p9 p21 p24 rfl
     ·
      rcases Nat.lt_or_ge n 3872 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3870 with r6 | l6
       ·
        obtain rfl : n = 3869 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p6 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3871 with r7 | l7
        ·
         obtain rfl : n = 3870 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p7 p13 p29 rfl
        ·
         obtain rfl : n = 3871 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p10 p18 p26 rfl
      ·
       rcases Nat.lt_or_ge n 3873 with r6 | l6
       ·
        obtain rfl : n = 3872 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p14 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3874 with r7 | l7
        ·
         obtain rfl : n = 3873 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p4 p5 p31 rfl
        ·
         obtain rfl : n = 3874 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p10 p14 p28 rfl
    ·
     rcases Nat.lt_or_ge n 3881 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3878 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3876 with r6 | l6
       ·
        obtain rfl : n = 3875 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p3 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3877 with r7 | l7
        ·
         obtain rfl : n = 3876 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p15 p28 rfl
        ·
         obtain rfl : n = 3877 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p6 p31 rfl
      ·
       rcases Nat.lt_or_ge n 3879 with r6 | l6
       ·
        obtain rfl : n = 3878 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p12 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 3880 with r7 | l7
        ·
         obtain rfl : n = 3879 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p10 p18 p26 rfl
        ·
         obtain rfl : n = 3880 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p14 p20 p23 rfl
     ·
      rcases Nat.lt_or_ge n 3884 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3882 with r6 | l6
       ·
        obtain rfl : n = 3881 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p5 p11 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3883 with r7 | l7
        ·
         obtain rfl : n = 3882 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p23 p23 rfl
        ·
         obtain rfl : n = 3883 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p5 p18 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3885 with r6 | l6
       ·
        obtain rfl : n = 3884 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p8 p15 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3886 with r7 | l7
        ·
         obtain rfl : n = 3885 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p6 p31 rfl
        ·
         obtain rfl : n = 3886 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p7 p10 p30 rfl
   ·
    rcases Nat.lt_or_ge n 3899 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3893 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3890 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3888 with r6 | l6
       ·
        obtain rfl : n = 3887 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p5 p5 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3889 with r7 | l7
        ·
         obtain rfl : n = 3888 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p22 p24 rfl
        ·
         obtain rfl : n = 3889 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p5 p14 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3891 with r6 | l6
       ·
        obtain rfl : n = 3890 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3892 with r7 | l7
        ·
         obtain rfl : n = 3891 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p18 p27 rfl
        ·
         obtain rfl : n = 3892 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p4 p6 p31 rfl
     ·
      rcases Nat.lt_or_ge n 3896 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3894 with r6 | l6
       ·
        obtain rfl : n = 3893 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p12 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3895 with r7 | l7
        ·
         obtain rfl : n = 3894 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p18 p24 rfl
        ·
         obtain rfl : n = 3895 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p5 p5 p31 rfl
      ·
       rcases Nat.lt_or_ge n 3897 with r6 | l6
       ·
        obtain rfl : n = 3896 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p16 p21 p21 rfl
       ·
        rcases Nat.lt_or_ge n 3898 with r7 | l7
        ·
         obtain rfl : n = 3897 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p14 p29 rfl
        ·
         obtain rfl : n = 3898 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p1 p1 p20 p26 rfl
    ·
     rcases Nat.lt_or_ge n 3905 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3902 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3900 with r6 | l6
       ·
        obtain rfl : n = 3899 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p4 p8 p15 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3901 with r7 | l7
        ·
         obtain rfl : n = 3900 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p4 p6 p31 rfl
        ·
         obtain rfl : n = 3901 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p12 p20 p24 rfl
      ·
       rcases Nat.lt_or_ge n 3903 with r6 | l6
       ·
        obtain rfl : n = 3902 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p7 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3904 with r7 | l7
        ·
         obtain rfl : n = 3903 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p20 p26 rfl
        ·
         obtain rfl : n = 3904 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p8 p13 p29 rfl
     ·
      rcases Nat.lt_or_ge n 3908 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3906 with r6 | l6
       ·
        obtain rfl : n = 3905 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p11 p11 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3907 with r7 | l7
        ·
         obtain rfl : n = 3906 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p22 p23 rfl
        ·
         obtain rfl : n = 3907 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p7 p31 rfl
      ·
       rcases Nat.lt_or_ge n 3909 with r6 | l6
       ·
        obtain rfl : n = 3908 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p11 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3910 with r7 | l7
        ·
         obtain rfl : n = 3909 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p7 p10 p30 rfl
        ·
         obtain rfl : n = 3910 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p2 p6 p18 p27 rfl
  ·
   rcases Nat.lt_or_ge n 3935 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3923 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3917 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3914 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3912 with r6 | l6
       ·
        obtain rfl : n = 3911 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p2 p3 p20 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3913 with r7 | l7
        ·
         obtain rfl : n = 3912 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p21 p25 rfl
        ·
         obtain rfl : n = 3913 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p11 p11 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3915 with r6 | l6
       ·
        obtain rfl : n = 3914 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p12 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3916 with r7 | l7
        ·
         obtain rfl : n = 3915 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p7 p31 rfl
        ·
         obtain rfl : n = 3916 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p6 p14 p29 rfl
     ·
      rcases Nat.lt_or_ge n 3920 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3918 with r6 | l6
       ·
        obtain rfl : n = 3917 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p15 p18 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3919 with r7 | l7
        ·
         obtain rfl : n = 3918 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p18 p27 rfl
        ·
         obtain rfl : n = 3919 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p12 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3921 with r6 | l6
       ·
        obtain rfl : n = 3920 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3922 with r7 | l7
        ·
         obtain rfl : n = 3921 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p9 p30 rfl
        ·
         obtain rfl : n = 3922 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p5 p6 p31 rfl
    ·
     rcases Nat.lt_or_ge n 3929 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3926 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3924 with r6 | l6
       ·
        obtain rfl : n = 3923 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p3 p7 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3925 with r7 | l7
        ·
         obtain rfl : n = 3924 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p19 p24 rfl
        ·
         obtain rfl : n = 3925 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p12 p13 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3927 with r6 | l6
       ·
        obtain rfl : n = 3926 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p20 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3928 with r7 | l7
        ·
         obtain rfl : n = 3927 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p12 p30 rfl
        ·
         obtain rfl : n = 3928 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p8 p10 p30 rfl
     ·
      rcases Nat.lt_or_ge n 3932 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3930 with r6 | l6
       ·
        obtain rfl : n = 3929 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p9 p9 p30 rfl
       ·
        rcases Nat.lt_or_ge n 3931 with r7 | l7
        ·
         obtain rfl : n = 3930 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p7 p31 rfl
        ·
         obtain rfl : n = 3931 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p11 p18 p26 rfl
      ·
       rcases Nat.lt_or_ge n 3933 with r6 | l6
       ·
        obtain rfl : n = 3932 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p14 p19 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3934 with r7 | l7
        ·
         obtain rfl : n = 3933 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p16 p19 p23 rfl
        ·
         obtain rfl : n = 3934 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p11 p14 p28 rfl
   ·
    rcases Nat.lt_or_ge n 3947 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3941 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3938 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3936 with r6 | l6
       ·
        obtain rfl : n = 3935 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p14 p16 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3937 with r7 | l7
        ·
         obtain rfl : n = 3936 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p8 p10 p30 rfl
        ·
         obtain rfl : n = 3937 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p5 p6 p31 rfl
      ·
       rcases Nat.lt_or_ge n 3939 with r6 | l6
       ·
        obtain rfl : n = 3938 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p7 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3940 with r7 | l7
        ·
         obtain rfl : n = 3939 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p21 p25 rfl
        ·
         obtain rfl : n = 3940 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p11 p17 p17 p22 rfl
     ·
      rcases Nat.lt_or_ge n 3944 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3942 with r6 | l6
       ·
        obtain rfl : n = 3941 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p6 p6 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3943 with r7 | l7
        ·
         obtain rfl : n = 3942 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p12 p30 rfl
        ·
         obtain rfl : n = 3943 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p14 p16 p26 rfl
      ·
       rcases Nat.lt_or_ge n 3945 with r6 | l6
       ·
        obtain rfl : n = 3944 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p8 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3946 with r7 | l7
        ·
         obtain rfl : n = 3945 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p17 p28 rfl
        ·
         obtain rfl : n = 3946 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p7 p11 p30 rfl
    ·
     rcases Nat.lt_or_ge n 3953 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3950 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3948 with r6 | l6
       ·
        obtain rfl : n = 3947 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p6 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3949 with r7 | l7
        ·
         obtain rfl : n = 3948 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p20 p26 rfl
        ·
         obtain rfl : n = 3949 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p8 p31 rfl
      ·
       rcases Nat.lt_or_ge n 3951 with r6 | l6
       ·
        obtain rfl : n = 3950 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p17 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3952 with r7 | l7
        ·
         obtain rfl : n = 3951 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p21 p23 rfl
        ·
         obtain rfl : n = 3952 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p7 p31 rfl
     ·
      rcases Nat.lt_or_ge n 3956 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3954 with r6 | l6
       ·
        obtain rfl : n = 3953 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 3955 with r7 | l7
        ·
         obtain rfl : n = 3954 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p14 p29 rfl
        ·
         obtain rfl : n = 3955 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p6 p18 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3957 with r6 | l6
       ·
        obtain rfl : n = 3956 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p15 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3958 with r7 | l7
        ·
         obtain rfl : n = 3957 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p8 p31 rfl
        ·
         obtain rfl : n = 3958 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p2 p3 p17 p28 rfl

private lemma range_7 (n : ℕ) (l0 : 3959 ≤ n) (r0 : n < 4055) : Target n := by
  rcases Nat.lt_or_ge n 4007 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 3983 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3971 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3965 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3962 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3960 with r6 | l6
       ·
        obtain rfl : n = 3959 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p3 p13 p21 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3961 with r7 | l7
        ·
         obtain rfl : n = 3960 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p7 p31 rfl
        ·
         obtain rfl : n = 3961 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p15 p29 rfl
      ·
       rcases Nat.lt_or_ge n 3963 with r6 | l6
       ·
        obtain rfl : n = 3962 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3964 with r7 | l7
        ·
         obtain rfl : n = 3963 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p20 p25 rfl
        ·
         obtain rfl : n = 3964 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p12 p30 rfl
     ·
      rcases Nat.lt_or_ge n 3968 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3966 with r6 | l6
       ·
        obtain rfl : n = 3965 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p3 p8 p31 rfl
       ·
        rcases Nat.lt_or_ge n 3967 with r7 | l7
        ·
         obtain rfl : n = 3966 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p22 p23 rfl
        ·
         obtain rfl : n = 3967 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p15 p15 p16 p22 rfl
      ·
       rcases Nat.lt_or_ge n 3969 with r6 | l6
       ·
        obtain rfl : n = 3968 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p16 p21 p21 rfl
       ·
        rcases Nat.lt_or_ge n 3970 with r7 | l7
        ·
         obtain rfl : n = 3969 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p15 p29 rfl
        ·
         obtain rfl : n = 3970 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p8 p23 p23 rfl
    ·
     rcases Nat.lt_or_ge n 3977 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3974 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3972 with r6 | l6
       ·
        obtain rfl : n = 3971 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p10 p20 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3973 with r7 | l7
        ·
         obtain rfl : n = 3972 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p8 p31 rfl
        ·
         obtain rfl : n = 3973 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p17 p28 rfl
      ·
       rcases Nat.lt_or_ge n 3975 with r6 | l6
       ·
        obtain rfl : n = 3974 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p11 p22 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3976 with r7 | l7
        ·
         obtain rfl : n = 3975 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p20 p26 rfl
        ·
         obtain rfl : n = 3976 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p7 p22 p24 rfl
     ·
      rcases Nat.lt_or_ge n 3980 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3978 with r6 | l6
       ·
        obtain rfl : n = 3977 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 3979 with r7 | l7
        ·
         obtain rfl : n = 3978 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p16 p19 p23 rfl
        ·
         obtain rfl : n = 3979 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p7 p31 rfl
      ·
       rcases Nat.lt_or_ge n 3981 with r6 | l6
       ·
        obtain rfl : n = 3980 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p19 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3982 with r7 | l7
        ·
         obtain rfl : n = 3981 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p21 p24 rfl
        ·
         obtain rfl : n = 3982 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p9 p10 p30 rfl
   ·
    rcases Nat.lt_or_ge n 3995 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3989 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3986 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3984 with r6 | l6
       ·
        obtain rfl : n = 3983 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p3 p6 p20 p26 rfl
       ·
        rcases Nat.lt_or_ge n 3985 with r7 | l7
        ·
         obtain rfl : n = 3984 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p15 p29 rfl
        ·
         obtain rfl : n = 3985 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p19 p27 rfl
      ·
       rcases Nat.lt_or_ge n 3987 with r6 | l6
       ·
        obtain rfl : n = 3986 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p12 p16 p27 rfl
       ·
        rcases Nat.lt_or_ge n 3988 with r7 | l7
        ·
         obtain rfl : n = 3987 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p20 p21 rfl
        ·
         obtain rfl : n = 3988 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p8 p11 p30 rfl
     ·
      rcases Nat.lt_or_ge n 3992 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3990 with r6 | l6
       ·
        obtain rfl : n = 3989 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p15 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 3991 with r7 | l7
        ·
         obtain rfl : n = 3990 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p18 p27 rfl
        ·
         obtain rfl : n = 3991 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p12 p30 rfl
      ·
       rcases Nat.lt_or_ge n 3993 with r6 | l6
       ·
        obtain rfl : n = 3992 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p15 p29 rfl
       ·
        rcases Nat.lt_or_ge n 3994 with r7 | l7
        ·
         obtain rfl : n = 3993 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p19 p27 rfl
        ·
         obtain rfl : n = 3994 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p5 p8 p31 rfl
    ·
     rcases Nat.lt_or_ge n 4001 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 3998 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 3996 with r6 | l6
       ·
        obtain rfl : n = 3995 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p5 p17 p28 rfl
       ·
        rcases Nat.lt_or_ge n 3997 with r7 | l7
        ·
         obtain rfl : n = 3996 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p14 p29 rfl
        ·
         obtain rfl : n = 3997 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p15 p20 p23 rfl
      ·
       rcases Nat.lt_or_ge n 3999 with r6 | l6
       ·
        obtain rfl : n = 3998 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p9 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4000 with r7 | l7
        ·
         obtain rfl : n = 3999 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p12 p30 rfl
        ·
         obtain rfl : n = 4000 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p7 p21 p25 rfl
     ·
      rcases Nat.lt_or_ge n 4004 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4002 with r6 | l6
       ·
        obtain rfl : n = 4001 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p3 p19 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4003 with r7 | l7
        ·
         obtain rfl : n = 4002 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p8 p31 rfl
        ·
         obtain rfl : n = 4003 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p9 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4005 with r6 | l6
       ·
        obtain rfl : n = 4004 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p8 p14 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4006 with r7 | l7
        ·
         obtain rfl : n = 4005 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p13 p30 rfl
        ·
         obtain rfl : n = 4006 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p2 p5 p15 p29 rfl
  ·
   rcases Nat.lt_or_ge n 4031 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4019 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4013 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4010 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4008 with r6 | l6
       ·
        obtain rfl : n = 4007 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p4 p4 p15 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4009 with r7 | l7
        ·
         obtain rfl : n = 4008 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p19 p27 rfl
        ·
         obtain rfl : n = 4009 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p23 p24 rfl
      ·
       rcases Nat.lt_or_ge n 4011 with r6 | l6
       ·
        obtain rfl : n = 4010 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p13 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4012 with r7 | l7
        ·
         obtain rfl : n = 4011 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p9 p31 rfl
        ·
         obtain rfl : n = 4012 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p15 p20 p23 rfl
     ·
      rcases Nat.lt_or_ge n 4016 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4014 with r6 | l6
       ·
        obtain rfl : n = 4013 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p20 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4015 with r7 | l7
        ·
         obtain rfl : n = 4014 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p23 p24 rfl
        ·
         obtain rfl : n = 4015 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p7 p11 p11 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4017 with r6 | l6
       ·
        obtain rfl : n = 4016 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4018 with r7 | l7
        ·
         obtain rfl : n = 4017 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p7 p31 rfl
        ·
         obtain rfl : n = 4018 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p3 p13 p30 rfl
    ·
     rcases Nat.lt_or_ge n 4025 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4022 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4020 with r6 | l6
       ·
        obtain rfl : n = 4019 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p8 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4021 with r7 | l7
        ·
         obtain rfl : n = 4020 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p6 p20 p26 rfl
        ·
         obtain rfl : n = 4021 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p8 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4023 with r6 | l6
       ·
        obtain rfl : n = 4022 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p23 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4024 with r7 | l7
        ·
         obtain rfl : n = 4023 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p20 p25 rfl
        ·
         obtain rfl : n = 4024 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p18 p19 p22 rfl
     ·
      rcases Nat.lt_or_ge n 4028 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4026 with r6 | l6
       ·
        obtain rfl : n = 4025 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p7 p7 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4027 with r7 | l7
        ·
         obtain rfl : n = 4026 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p9 p31 rfl
        ·
         obtain rfl : n = 4027 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p8 p21 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4029 with r6 | l6
       ·
        obtain rfl : n = 4028 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p14 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4030 with r7 | l7
        ·
         obtain rfl : n = 4029 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p12 p30 rfl
        ·
         obtain rfl : n = 4030 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p5 p19 p27 rfl
   ·
    rcases Nat.lt_or_ge n 4043 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4037 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4034 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4032 with r6 | l6
       ·
        obtain rfl : n = 4031 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p3 p11 p20 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4033 with r7 | l7
        ·
         obtain rfl : n = 4032 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p18 p19 p22 rfl
        ·
         obtain rfl : n = 4033 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p13 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4035 with r6 | l6
       ·
        obtain rfl : n = 4034 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p9 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4036 with r7 | l7
        ·
         obtain rfl : n = 4035 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p8 p18 p27 rfl
        ·
         obtain rfl : n = 4036 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p7 p20 p26 rfl
     ·
      rcases Nat.lt_or_ge n 4040 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4038 with r6 | l6
       ·
        obtain rfl : n = 4037 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p4 p23 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4039 with r7 | l7
        ·
         obtain rfl : n = 4038 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p19 p27 rfl
        ·
         obtain rfl : n = 4039 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p9 p23 p23 rfl
      ·
       rcases Nat.lt_or_ge n 4041 with r6 | l6
       ·
        obtain rfl : n = 4040 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p7 p7 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4042 with r7 | l7
        ·
         obtain rfl : n = 4041 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p19 p24 rfl
        ·
         obtain rfl : n = 4042 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p9 p11 p30 rfl
    ·
     rcases Nat.lt_or_ge n 4049 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4046 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4044 with r6 | l6
       ·
        obtain rfl : n = 4043 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p10 p10 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4045 with r7 | l7
        ·
         obtain rfl : n = 4044 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p18 p27 rfl
        ·
         obtain rfl : n = 4045 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p13 p19 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4047 with r6 | l6
       ·
        obtain rfl : n = 4046 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p11 p20 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4048 with r7 | l7
        ·
         obtain rfl : n = 4047 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p18 p19 p22 rfl
        ·
         obtain rfl : n = 4048 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p9 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4052 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4050 with r6 | l6
       ·
        obtain rfl : n = 4049 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4051 with r7 | l7
        ·
         obtain rfl : n = 4050 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p14 p29 rfl
        ·
         obtain rfl : n = 4051 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p22 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4053 with r6 | l6
       ·
        obtain rfl : n = 4052 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p16 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4054 with r7 | l7
        ·
         obtain rfl : n = 4053 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p13 p19 p25 rfl
        ·
         obtain rfl : n = 4054 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p6 p9 p10 p30 rfl

private lemma range_8 (n : ℕ) (l0 : 4055 ≤ n) (r0 : n < 4151) : Target n := by
  rcases Nat.lt_or_ge n 4103 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4079 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4067 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4061 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4058 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4056 with r6 | l6
       ·
        obtain rfl : n = 4055 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p2 p5 p13 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4057 with r7 | l7
        ·
         obtain rfl : n = 4056 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p22 p25 rfl
        ·
         obtain rfl : n = 4057 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p16 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4059 with r6 | l6
       ·
        obtain rfl : n = 4058 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p9 p14 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4060 with r7 | l7
        ·
         obtain rfl : n = 4059 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p10 p31 rfl
        ·
         obtain rfl : n = 4060 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p7 p17 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4064 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4062 with r6 | l6
       ·
        obtain rfl : n = 4061 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p14 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 4063 with r7 | l7
        ·
         obtain rfl : n = 4062 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p7 p7 p31 rfl
        ·
         obtain rfl : n = 4063 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p17 p19 p23 rfl
      ·
       rcases Nat.lt_or_ge n 4065 with r6 | l6
       ·
        obtain rfl : n = 4064 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p10 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4066 with r7 | l7
        ·
         obtain rfl : n = 4065 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p16 p29 rfl
        ·
         obtain rfl : n = 4066 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p4 p10 p10 p30 rfl
    ·
     rcases Nat.lt_or_ge n 4073 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4070 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4068 with r6 | l6
       ·
        obtain rfl : n = 4067 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p5 p23 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4069 with r7 | l7
        ·
         obtain rfl : n = 4068 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p7 p17 p28 rfl
        ·
         obtain rfl : n = 4069 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p21 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4071 with r6 | l6
       ·
        obtain rfl : n = 4070 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p9 p13 p14 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4072 with r7 | l7
        ·
         obtain rfl : n = 4071 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p15 p29 rfl
        ·
         obtain rfl : n = 4072 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p3 p10 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4076 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4074 with r6 | l6
       ·
        obtain rfl : n = 4073 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4075 with r7 | l7
        ·
         obtain rfl : n = 4074 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p21 p26 rfl
        ·
         obtain rfl : n = 4075 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p9 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4077 with r6 | l6
       ·
        obtain rfl : n = 4076 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p14 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4078 with r7 | l7
        ·
         obtain rfl : n = 4077 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p18 p28 rfl
        ·
         obtain rfl : n = 4078 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p11 p19 p26 rfl
   ·
    rcases Nat.lt_or_ge n 4091 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4085 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4082 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4080 with r6 | l6
       ·
        obtain rfl : n = 4079 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p4 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4081 with r7 | l7
        ·
         obtain rfl : n = 4080 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p16 p29 rfl
        ·
         obtain rfl : n = 4081 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p9 p21 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4083 with r6 | l6
       ·
        obtain rfl : n = 4082 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p18 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4084 with r7 | l7
        ·
         obtain rfl : n = 4083 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p9 p31 rfl
        ·
         obtain rfl : n = 4084 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p14 p20 p24 rfl
     ·
      rcases Nat.lt_or_ge n 4088 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4086 with r6 | l6
       ·
        obtain rfl : n = 4085 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p16 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4087 with r7 | l7
        ·
         obtain rfl : n = 4086 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p23 p24 rfl
        ·
         obtain rfl : n = 4087 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p10 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4089 with r6 | l6
       ·
        obtain rfl : n = 4088 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p16 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4090 with r7 | l7
        ·
         obtain rfl : n = 4089 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p9 p18 p27 rfl
        ·
         obtain rfl : n = 4090 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p3 p18 p28 rfl
    ·
     rcases Nat.lt_or_ge n 4097 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4094 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4092 with r6 | l6
       ·
        obtain rfl : n = 4091 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p6 p8 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4093 with r7 | l7
        ·
         obtain rfl : n = 4092 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p7 p9 p10 p30 rfl
        ·
         obtain rfl : n = 4093 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p16 p20 p23 rfl
      ·
       rcases Nat.lt_or_ge n 4095 with r6 | l6
       ·
        obtain rfl : n = 4094 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p6 p23 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4096 with r7 | l7
        ·
         obtain rfl : n = 4095 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p19 p27 rfl
        ·
         obtain rfl : n = 4096 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p9 p21 p25 rfl
     ·
      rcases Nat.lt_or_ge n 4100 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4098 with r6 | l6
       ·
        obtain rfl : n = 4097 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p1 p1 p14 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4099 with r7 | l7
        ·
         obtain rfl : n = 4098 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p18 p28 rfl
        ·
         obtain rfl : n = 4099 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p14 p20 p24 rfl
      ·
       rcases Nat.lt_or_ge n 4101 with r6 | l6
       ·
        obtain rfl : n = 4100 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p10 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4102 with r7 | l7
        ·
         obtain rfl : n = 4101 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p22 p25 rfl
        ·
         obtain rfl : n = 4102 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p2 p2 p14 p30 rfl
  ·
   rcases Nat.lt_or_ge n 4127 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4115 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4109 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4106 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4104 with r6 | l6
       ·
        obtain rfl : n = 4103 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p2 p10 p11 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4105 with r7 | l7
        ·
         obtain rfl : n = 4104 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p5 p23 p24 rfl
        ·
         obtain rfl : n = 4105 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p18 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4107 with r6 | l6
       ·
        obtain rfl : n = 4106 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p12 p20 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4108 with r7 | l7
        ·
         obtain rfl : n = 4107 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p18 p25 rfl
        ·
         obtain rfl : n = 4108 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p13 p14 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4112 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4110 with r6 | l6
       ·
        obtain rfl : n = 4109 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p5 p10 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4111 with r7 | l7
        ·
         obtain rfl : n = 4110 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p14 p30 rfl
        ·
         obtain rfl : n = 4111 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p10 p14 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4113 with r6 | l6
       ·
        obtain rfl : n = 4112 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p9 p10 p22 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4114 with r7 | l7
        ·
         obtain rfl : n = 4113 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p9 p31 rfl
        ·
         obtain rfl : n = 4114 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p12 p20 p25 rfl
    ·
     rcases Nat.lt_or_ge n 4121 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4118 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4116 with r6 | l6
       ·
        obtain rfl : n = 4115 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p20 p20 p20 rfl
       ·
        rcases Nat.lt_or_ge n 4117 with r7 | l7
        ·
         obtain rfl : n = 4116 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p17 p27 rfl
        ·
         obtain rfl : n = 4117 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p5 p10 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4119 with r6 | l6
       ·
        obtain rfl : n = 4118 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p3 p14 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4120 with r7 | l7
        ·
         obtain rfl : n = 4119 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p11 p31 rfl
        ·
         obtain rfl : n = 4120 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p7 p13 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4124 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4122 with r6 | l6
       ·
        obtain rfl : n = 4121 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p7 p9 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4123 with r7 | l7
        ·
         obtain rfl : n = 4122 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p10 p23 p23 rfl
        ·
         obtain rfl : n = 4123 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p20 p20 p20 rfl
      ·
       rcases Nat.lt_or_ge n 4125 with r6 | l6
       ·
        obtain rfl : n = 4124 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p11 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4126 with r7 | l7
        ·
         obtain rfl : n = 4125 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p14 p30 rfl
        ·
         obtain rfl : n = 4126 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p4 p10 p11 p30 rfl
   ·
    rcases Nat.lt_or_ge n 4139 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4133 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4130 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4128 with r6 | l6
       ·
        obtain rfl : n = 4127 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p5 p18 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4129 with r7 | l7
        ·
         obtain rfl : n = 4128 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p22 p25 rfl
        ·
         obtain rfl : n = 4129 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p16 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4131 with r6 | l6
       ·
        obtain rfl : n = 4130 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p15 p18 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4132 with r7 | l7
        ·
         obtain rfl : n = 4131 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p13 p14 p28 rfl
        ·
         obtain rfl : n = 4132 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p1 p1 p20 p27 rfl
     ·
      rcases Nat.lt_or_ge n 4136 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4134 with r6 | l6
       ·
        obtain rfl : n = 4133 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p4 p14 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4135 with r7 | l7
        ·
         obtain rfl : n = 4134 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p21 p25 rfl
        ·
         obtain rfl : n = 4135 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p5 p18 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4137 with r6 | l6
       ·
        obtain rfl : n = 4136 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p10 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4138 with r7 | l7
        ·
         obtain rfl : n = 4137 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p20 p27 rfl
        ·
         obtain rfl : n = 4138 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p4 p20 p20 p20 rfl
    ·
     rcases Nat.lt_or_ge n 4145 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4142 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4140 with r6 | l6
       ·
        obtain rfl : n = 4139 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p4 p12 p17 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4141 with r7 | l7
        ·
         obtain rfl : n = 4140 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p22 p23 rfl
        ·
         obtain rfl : n = 4141 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p8 p15 p20 p23 rfl
      ·
       rcases Nat.lt_or_ge n 4143 with r6 | l6
       ·
        obtain rfl : n = 4142 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p10 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4144 with r7 | l7
        ·
         obtain rfl : n = 4143 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p7 p13 p30 rfl
        ·
         obtain rfl : n = 4144 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p6 p10 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4148 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4146 with r6 | l6
       ·
        obtain rfl : n = 4145 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p3 p20 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4147 with r7 | l7
        ·
         obtain rfl : n = 4146 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p21 p26 rfl
        ·
         obtain rfl : n = 4147 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p11 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4149 with r6 | l6
       ·
        obtain rfl : n = 4148 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p16 p16 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4150 with r7 | l7
        ·
         obtain rfl : n = 4149 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p10 p23 p23 rfl
        ·
         obtain rfl : n = 4150 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p4 p5 p18 p28 rfl

private lemma range_9 (n : ℕ) (l0 : 4151 ≤ n) (r0 : n < 4247) : Target n := by
  rcases Nat.lt_or_ge n 4199 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4175 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4163 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4157 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4154 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4152 with r6 | l6
       ·
        obtain rfl : n = 4151 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p4 p6 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4153 with r7 | l7
        ·
         obtain rfl : n = 4152 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p6 p16 p29 rfl
        ·
         obtain rfl : n = 4153 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p3 p20 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4155 with r6 | l6
       ·
        obtain rfl : n = 4154 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p18 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4156 with r7 | l7
        ·
         obtain rfl : n = 4155 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p9 p31 rfl
        ·
         obtain rfl : n = 4156 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p9 p17 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4160 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4158 with r6 | l6
       ·
        obtain rfl : n = 4157 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p10 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4159 with r7 | l7
        ·
         obtain rfl : n = 4158 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p21 p21 rfl
        ·
         obtain rfl : n = 4159 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p6 p10 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4161 with r6 | l6
       ·
        obtain rfl : n = 4160 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p20 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4162 with r7 | l7
        ·
         obtain rfl : n = 4161 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p19 p26 rfl
        ·
         obtain rfl : n = 4162 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p8 p13 p30 rfl
    ·
     rcases Nat.lt_or_ge n 4169 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4166 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4164 with r6 | l6
       ·
        obtain rfl : n = 4163 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p11 p11 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4165 with r7 | l7
        ·
         obtain rfl : n = 4164 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p9 p17 p28 rfl
        ·
         obtain rfl : n = 4165 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p11 p18 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4167 with r6 | l6
       ·
        obtain rfl : n = 4166 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4168 with r7 | l7
        ·
         obtain rfl : n = 4167 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p16 p29 rfl
        ·
         obtain rfl : n = 4168 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p4 p20 p27 rfl
     ·
      rcases Nat.lt_or_ge n 4172 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4170 with r6 | l6
       ·
        obtain rfl : n = 4169 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p5 p11 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4171 with r7 | l7
        ·
         obtain rfl : n = 4170 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p20 p26 rfl
        ·
         obtain rfl : n = 4171 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p11 p14 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4173 with r6 | l6
       ·
        obtain rfl : n = 4172 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p5 p5 p18 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4174 with r7 | l7
        ·
         obtain rfl : n = 4173 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p11 p18 p27 rfl
        ·
         obtain rfl : n = 4174 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p6 p14 p30 rfl
   ·
    rcases Nat.lt_or_ge n 4187 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4181 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4178 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4176 with r6 | l6
       ·
        obtain rfl : n = 4175 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p3 p7 p16 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4177 with r7 | l7
        ·
         obtain rfl : n = 4176 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p20 p22 rfl
        ·
         obtain rfl : n = 4177 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p5 p11 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4179 with r6 | l6
       ·
        obtain rfl : n = 4178 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p15 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 4180 with r7 | l7
        ·
         obtain rfl : n = 4179 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p11 p14 p29 rfl
        ·
         obtain rfl : n = 4180 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p6 p13 p14 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4184 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4182 with r6 | l6
       ·
        obtain rfl : n = 4181 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p18 p21 p21 rfl
       ·
        rcases Nat.lt_or_ge n 4183 with r7 | l7
        ·
         obtain rfl : n = 4182 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p17 p29 rfl
        ·
         obtain rfl : n = 4183 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p4 p20 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4185 with r6 | l6
       ·
        obtain rfl : n = 4184 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p21 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4186 with r7 | l7
        ·
         obtain rfl : n = 4185 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p8 p13 p30 rfl
        ·
         obtain rfl : n = 4186 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p10 p12 p30 rfl
    ·
     rcases Nat.lt_or_ge n 4193 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4190 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4188 with r6 | l6
       ·
        obtain rfl : n = 4187 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p2 p17 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4189 with r7 | l7
        ·
         obtain rfl : n = 4188 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p11 p18 p27 rfl
        ·
         obtain rfl : n = 4189 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p7 p22 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4191 with r6 | l6
       ·
        obtain rfl : n = 4190 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p15 p15 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4192 with r7 | l7
        ·
         obtain rfl : n = 4191 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p19 p27 rfl
        ·
         obtain rfl : n = 4192 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p7 p18 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4196 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4194 with r6 | l6
       ·
        obtain rfl : n = 4193 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p15 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4195 with r7 | l7
        ·
         obtain rfl : n = 4194 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p21 p25 rfl
        ·
         obtain rfl : n = 4195 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p17 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4197 with r6 | l6
       ·
        obtain rfl : n = 4196 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p11 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4198 with r7 | l7
        ·
         obtain rfl : n = 4197 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p20 p25 rfl
        ·
         obtain rfl : n = 4198 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p3 p15 p15 p27 rfl
  ·
   rcases Nat.lt_or_ge n 4223 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4211 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4205 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4202 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4200 with r6 | l6
       ·
        obtain rfl : n = 4199 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p3 p9 p19 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4201 with r7 | l7
        ·
         obtain rfl : n = 4200 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p14 p28 rfl
        ·
         obtain rfl : n = 4201 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p17 p17 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4203 with r6 | l6
       ·
        obtain rfl : n = 4202 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p12 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4204 with r7 | l7
        ·
         obtain rfl : n = 4203 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p16 p18 p25 rfl
        ·
         obtain rfl : n = 4204 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p6 p11 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4208 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4206 with r6 | l6
       ·
        obtain rfl : n = 4205 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p13 p20 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4207 with r7 | l7
        ·
         obtain rfl : n = 4206 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p12 p19 p26 rfl
        ·
         obtain rfl : n = 4207 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p12 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4209 with r6 | l6
       ·
        obtain rfl : n = 4208 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4210 with r7 | l7
        ·
         obtain rfl : n = 4209 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p20 p27 rfl
        ·
         obtain rfl : n = 4210 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p4 p17 p29 rfl
    ·
     rcases Nat.lt_or_ge n 4217 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4214 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4212 with r6 | l6
       ·
        obtain rfl : n = 4211 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p16 p18 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4213 with r7 | l7
        ·
         obtain rfl : n = 4212 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p14 p30 rfl
        ·
         obtain rfl : n = 4213 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p24 p24 rfl
      ·
       rcases Nat.lt_or_ge n 4215 with r6 | l6
       ·
        obtain rfl : n = 4214 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p15 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4216 with r7 | l7
        ·
         obtain rfl : n = 4215 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p12 p31 rfl
        ·
         obtain rfl : n = 4216 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p8 p10 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4220 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4218 with r6 | l6
       ·
        obtain rfl : n = 4217 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p10 p17 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4219 with r7 | l7
        ·
         obtain rfl : n = 4218 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p24 p24 rfl
        ·
         obtain rfl : n = 4219 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p15 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4221 with r6 | l6
       ·
        obtain rfl : n = 4220 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p23 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4222 with r7 | l7
        ·
         obtain rfl : n = 4221 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p18 p20 p22 rfl
        ·
         obtain rfl : n = 4222 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p1 p1 p23 p25 rfl
   ·
    rcases Nat.lt_or_ge n 4235 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4229 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4226 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4224 with r6 | l6
       ·
        obtain rfl : n = 4223 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p3 p3 p12 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4225 with r7 | l7
        ·
         obtain rfl : n = 4224 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p19 p28 rfl
        ·
         obtain rfl : n = 4225 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p13 p15 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4227 with r6 | l6
       ·
        obtain rfl : n = 4226 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4228 with r7 | l7
        ·
         obtain rfl : n = 4227 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p23 p25 rfl
        ·
         obtain rfl : n = 4228 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p10 p15 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4232 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4230 with r6 | l6
       ·
        obtain rfl : n = 4229 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p19 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4231 with r7 | l7
        ·
         obtain rfl : n = 4230 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p12 p31 rfl
        ·
         obtain rfl : n = 4231 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p8 p22 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4233 with r6 | l6
       ·
        obtain rfl : n = 4232 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p17 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4234 with r7 | l7
        ·
         obtain rfl : n = 4233 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p13 p15 p28 rfl
        ·
         obtain rfl : n = 4234 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p7 p11 p31 rfl
    ·
     rcases Nat.lt_or_ge n 4241 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4238 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4236 with r6 | l6
       ·
        obtain rfl : n = 4235 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p3 p23 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4237 with r7 | l7
        ·
         obtain rfl : n = 4236 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p10 p15 p29 rfl
        ·
         obtain rfl : n = 4237 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p19 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4239 with r6 | l6
       ·
        obtain rfl : n = 4238 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p12 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4240 with r7 | l7
        ·
         obtain rfl : n = 4239 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p8 p10 p31 rfl
        ·
         obtain rfl : n = 4240 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p5 p17 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4244 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4242 with r6 | l6
       ·
        obtain rfl : n = 4241 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p4 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4243 with r7 | l7
        ·
         obtain rfl : n = 4242 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p15 p30 rfl
        ·
         obtain rfl : n = 4243 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p3 p23 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4245 with r6 | l6
       ·
        obtain rfl : n = 4244 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p7 p10 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4246 with r7 | l7
        ·
         obtain rfl : n = 4245 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p19 p28 rfl
        ·
         obtain rfl : n = 4246 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p2 p11 p12 p30 rfl

private lemma range_10 (n : ℕ) (l0 : 4247 ≤ n) (r0 : n < 4343) : Target n := by
  rcases Nat.lt_or_ge n 4295 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4271 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4259 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4253 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4250 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4248 with r6 | l6
       ·
        obtain rfl : n = 4247 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p2 p7 p20 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4249 with r7 | l7
        ·
         obtain rfl : n = 4248 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p18 p27 rfl
        ·
         obtain rfl : n = 4249 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p4 p24 p24 rfl
      ·
       rcases Nat.lt_or_ge n 4251 with r6 | l6
       ·
        obtain rfl : n = 4250 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p23 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4252 with r7 | l7
        ·
         obtain rfl : n = 4251 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p10 p15 p29 rfl
        ·
         obtain rfl : n = 4252 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p4 p19 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4256 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4254 with r6 | l6
       ·
        obtain rfl : n = 4253 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p12 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4255 with r7 | l7
        ·
         obtain rfl : n = 4254 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p14 p30 rfl
        ·
         obtain rfl : n = 4255 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p7 p20 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4257 with r6 | l6
       ·
        obtain rfl : n = 4256 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p16 p21 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4258 with r7 | l7
        ·
         obtain rfl : n = 4257 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p7 p11 p31 rfl
        ·
         obtain rfl : n = 4258 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p1 p1 p22 p26 rfl
    ·
     rcases Nat.lt_or_ge n 4265 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4262 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4260 with r6 | l6
       ·
        obtain rfl : n = 4259 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p6 p17 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4261 with r7 | l7
        ·
         obtain rfl : n = 4260 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p4 p19 p28 rfl
        ·
         obtain rfl : n = 4261 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p12 p22 p24 rfl
      ·
       rcases Nat.lt_or_ge n 4263 with r6 | l6
       ·
        obtain rfl : n = 4262 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4264 with r7 | l7
        ·
         obtain rfl : n = 4263 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p22 p26 rfl
        ·
         obtain rfl : n = 4264 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p15 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4268 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4266 with r6 | l6
       ·
        obtain rfl : n = 4265 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p4 p15 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4267 with r7 | l7
        ·
         obtain rfl : n = 4266 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p11 p21 p25 rfl
        ·
         obtain rfl : n = 4267 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p17 p19 p24 rfl
      ·
       rcases Nat.lt_or_ge n 4269 with r6 | l6
       ·
        obtain rfl : n = 4268 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p6 p11 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4270 with r7 | l7
        ·
         obtain rfl : n = 4269 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p11 p12 p30 rfl
        ·
         obtain rfl : n = 4270 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p9 p10 p31 rfl
   ·
    rcases Nat.lt_or_ge n 4283 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4277 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4274 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4272 with r6 | l6
       ·
        obtain rfl : n = 4271 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p3 p22 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4273 with r7 | l7
        ·
         obtain rfl : n = 4272 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p23 p25 rfl
        ·
         obtain rfl : n = 4273 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p4 p23 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4275 with r6 | l6
       ·
        obtain rfl : n = 4274 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p19 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4276 with r7 | l7
        ·
         obtain rfl : n = 4275 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p17 p19 p24 rfl
        ·
         obtain rfl : n = 4276 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p8 p11 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4280 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4278 with r6 | l6
       ·
        obtain rfl : n = 4277 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p10 p13 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4279 with r7 | l7
        ·
         obtain rfl : n = 4278 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p16 p17 p26 rfl
        ·
         obtain rfl : n = 4279 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p12 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4281 with r6 | l6
       ·
        obtain rfl : n = 4280 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p21 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4282 with r7 | l7
        ·
         obtain rfl : n = 4281 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p23 p24 rfl
        ·
         obtain rfl : n = 4282 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p5 p19 p28 rfl
    ·
     rcases Nat.lt_or_ge n 4289 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4286 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4284 with r6 | l6
       ·
        obtain rfl : n = 4283 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p9 p10 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4285 with r7 | l7
        ·
         obtain rfl : n = 4284 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p8 p11 p31 rfl
        ·
         obtain rfl : n = 4285 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p10 p13 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4287 with r6 | l6
       ·
        obtain rfl : n = 4286 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p22 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4288 with r7 | l7
        ·
         obtain rfl : n = 4287 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p12 p31 rfl
        ·
         obtain rfl : n = 4288 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p9 p18 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4292 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4290 with r6 | l6
       ·
        obtain rfl : n = 4289 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p8 p20 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4291 with r7 | l7
        ·
         obtain rfl : n = 4290 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p24 p24 rfl
        ·
         obtain rfl : n = 4291 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p15 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4293 with r6 | l6
       ·
        obtain rfl : n = 4292 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p5 p7 p20 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4294 with r7 | l7
        ·
         obtain rfl : n = 4293 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p13 p31 rfl
        ·
         obtain rfl : n = 4294 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p3 p4 p22 p26 rfl
  ·
   rcases Nat.lt_or_ge n 4319 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4307 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4301 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4298 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4296 with r6 | l6
       ·
        obtain rfl : n = 4295 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p4 p5 p23 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4297 with r7 | l7
        ·
         obtain rfl : n = 4296 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p9 p18 p28 rfl
        ·
         obtain rfl : n = 4297 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p7 p17 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4299 with r6 | l6
       ·
        obtain rfl : n = 4298 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p13 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4300 with r7 | l7
        ·
         obtain rfl : n = 4299 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p23 p25 rfl
        ·
         obtain rfl : n = 4300 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p10 p13 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4304 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4302 with r6 | l6
       ·
        obtain rfl : n = 4301 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p6 p19 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4303 with r7 | l7
        ·
         obtain rfl : n = 4302 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p6 p12 p31 rfl
        ·
         obtain rfl : n = 4303 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p21 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4305 with r6 | l6
       ·
        obtain rfl : n = 4304 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p10 p23 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4306 with r7 | l7
        ·
         obtain rfl : n = 4305 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p19 p21 p21 rfl
        ·
         obtain rfl : n = 4306 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p3 p13 p31 rfl
    ·
     rcases Nat.lt_or_ge n 4313 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4310 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4308 with r6 | l6
       ·
        obtain rfl : n = 4307 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p6 p23 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4309 with r7 | l7
        ·
         obtain rfl : n = 4308 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p21 p27 rfl
        ·
         obtain rfl : n = 4309 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p6 p19 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4311 with r6 | l6
       ·
        obtain rfl : n = 4310 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p16 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4312 with r7 | l7
        ·
         obtain rfl : n = 4311 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p23 p23 rfl
        ·
         obtain rfl : n = 4312 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p11 p19 p27 rfl
     ·
      rcases Nat.lt_or_ge n 4316 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4314 with r6 | l6
       ·
        obtain rfl : n = 4313 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p12 p20 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4315 with r7 | l7
        ·
         obtain rfl : n = 4314 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p18 p29 rfl
        ·
         obtain rfl : n = 4315 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p16 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4317 with r6 | l6
       ·
        obtain rfl : n = 4316 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4318 with r7 | l7
        ·
         obtain rfl : n = 4317 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p12 p31 rfl
        ·
         obtain rfl : n = 4318 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p6 p11 p12 p30 rfl
   ·
    rcases Nat.lt_or_ge n 4331 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4325 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4322 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4320 with r6 | l6
       ·
        obtain rfl : n = 4319 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p2 p18 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4321 with r7 | l7
        ·
         obtain rfl : n = 4320 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p11 p19 p27 rfl
        ·
         obtain rfl : n = 4321 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p13 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4323 with r6 | l6
       ·
        obtain rfl : n = 4322 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p15 p18 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4324 with r7 | l7
        ·
         obtain rfl : n = 4323 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p16 p30 rfl
        ·
         obtain rfl : n = 4324 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p10 p16 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4328 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4326 with r6 | l6
       ·
        obtain rfl : n = 4325 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p7 p12 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4327 with r7 | l7
        ·
         obtain rfl : n = 4326 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p10 p23 p24 rfl
        ·
         obtain rfl : n = 4327 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p18 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4329 with r6 | l6
       ·
        obtain rfl : n = 4328 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4330 with r7 | l7
        ·
         obtain rfl : n = 4329 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p15 p30 rfl
        ·
         obtain rfl : n = 4330 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p9 p11 p31 rfl
    ·
     rcases Nat.lt_or_ge n 4337 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4334 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4332 with r6 | l6
       ·
        obtain rfl : n = 4331 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p4 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4333 with r7 | l7
        ·
         obtain rfl : n = 4332 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p10 p16 p29 rfl
        ·
         obtain rfl : n = 4333 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p17 p18 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4335 with r6 | l6
       ·
        obtain rfl : n = 4334 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p13 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4336 with r7 | l7
        ·
         obtain rfl : n = 4335 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p22 p26 rfl
        ·
         obtain rfl : n = 4336 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p7 p24 p24 rfl
     ·
      rcases Nat.lt_or_ge n 4340 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4338 with r6 | l6
       ·
        obtain rfl : n = 4337 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p23 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4339 with r7 | l7
        ·
         obtain rfl : n = 4338 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p16 p30 rfl
        ·
         obtain rfl : n = 4339 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p7 p19 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4341 with r6 | l6
       ·
        obtain rfl : n = 4340 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p7 p12 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4342 with r7 | l7
        ·
         obtain rfl : n = 4341 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p21 p26 rfl
        ·
         obtain rfl : n = 4342 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p2 p4 p18 p29 rfl

private lemma range_11 (n : ℕ) (l0 : 4343 ≤ n) (r0 : n < 4439) : Target n := by
  rcases Nat.lt_or_ge n 4391 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4367 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4355 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4349 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4346 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4344 with r6 | l6
       ·
        obtain rfl : n = 4343 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p2 p5 p13 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4345 with r7 | l7
        ·
         obtain rfl : n = 4344 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p22 p24 rfl
        ·
         obtain rfl : n = 4345 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p13 p14 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4347 with r6 | l6
       ·
        obtain rfl : n = 4346 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p16 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4348 with r7 | l7
        ·
         obtain rfl : n = 4347 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p20 p23 rfl
        ·
         obtain rfl : n = 4348 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p6 p8 p11 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4352 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4350 with r6 | l6
       ·
        obtain rfl : n = 4349 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p10 p18 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4351 with r7 | l7
        ·
         obtain rfl : n = 4350 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p16 p19 p25 rfl
        ·
         obtain rfl : n = 4351 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p5 p13 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4353 with r6 | l6
       ·
        obtain rfl : n = 4352 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p13 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4354 with r7 | l7
        ·
         obtain rfl : n = 4353 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p21 p27 rfl
        ·
         obtain rfl : n = 4354 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p4 p4 p21 p27 rfl
    ·
     rcases Nat.lt_or_ge n 4361 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4358 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4356 with r6 | l6
       ·
        obtain rfl : n = 4355 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p18 p20 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4357 with r7 | l7
        ·
         obtain rfl : n = 4356 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p17 p18 p25 rfl
        ·
         obtain rfl : n = 4357 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p10 p18 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4359 with r6 | l6
       ·
        obtain rfl : n = 4358 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p16 p19 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4360 with r7 | l7
        ·
         obtain rfl : n = 4359 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p12 p31 rfl
        ·
         obtain rfl : n = 4360 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p16 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4364 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4362 with r6 | l6
       ·
        obtain rfl : n = 4361 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p5 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4363 with r7 | l7
        ·
         obtain rfl : n = 4362 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p7 p19 p28 rfl
        ·
         obtain rfl : n = 4363 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p6 p6 p15 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4365 with r6 | l6
       ·
        obtain rfl : n = 4364 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p18 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4366 with r7 | l7
        ·
         obtain rfl : n = 4365 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p4 p18 p29 rfl
        ·
         obtain rfl : n = 4366 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p4 p5 p13 p31 rfl
   ·
    rcases Nat.lt_or_ge n 4379 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4373 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4370 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4368 with r6 | l6
       ·
        obtain rfl : n = 4367 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p3 p8 p12 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4369 with r7 | l7
        ·
         obtain rfl : n = 4368 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p21 p25 rfl
        ·
         obtain rfl : n = 4369 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p10 p14 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4371 with r6 | l6
       ·
        obtain rfl : n = 4370 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p13 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4372 with r7 | l7
        ·
         obtain rfl : n = 4371 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p15 p30 rfl
        ·
         obtain rfl : n = 4372 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p5 p18 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4376 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4374 with r6 | l6
       ·
        obtain rfl : n = 4373 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p22 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4375 with r7 | l7
        ·
         obtain rfl : n = 4374 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p7 p15 p30 rfl
        ·
         obtain rfl : n = 4375 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p9 p11 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4377 with r6 | l6
       ·
        obtain rfl : n = 4376 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p20 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4378 with r7 | l7
        ·
         obtain rfl : n = 4377 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p10 p14 p30 rfl
        ·
         obtain rfl : n = 4378 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p6 p13 p31 rfl
    ·
     rcases Nat.lt_or_ge n 4385 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4382 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4380 with r6 | l6
       ·
        obtain rfl : n = 4379 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p8 p23 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4381 with r7 | l7
        ·
         obtain rfl : n = 4380 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p21 p27 rfl
        ·
         obtain rfl : n = 4381 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p20 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4383 with r6 | l6
       ·
        obtain rfl : n = 4382 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p16 p16 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4384 with r7 | l7
        ·
         obtain rfl : n = 4383 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p22 p25 rfl
        ·
         obtain rfl : n = 4384 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p11 p16 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4388 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4386 with r6 | l6
       ·
        obtain rfl : n = 4385 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p1 p1 p14 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4387 with r7 | l7
        ·
         obtain rfl : n = 4386 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p17 p21 p23 rfl
        ·
         obtain rfl : n = 4387 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p16 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4389 with r6 | l6
       ·
        obtain rfl : n = 4388 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p6 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4390 with r7 | l7
        ·
         obtain rfl : n = 4389 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p20 p28 rfl
        ·
         obtain rfl : n = 4390 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p2 p2 p14 p31 rfl
  ·
   rcases Nat.lt_or_ge n 4415 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4403 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4397 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4394 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4392 with r6 | l6
       ·
        obtain rfl : n = 4391 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p2 p6 p18 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4393 with r7 | l7
        ·
         obtain rfl : n = 4392 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p11 p16 p29 rfl
        ·
         obtain rfl : n = 4393 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p9 p17 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4395 with r6 | l6
       ·
        obtain rfl : n = 4394 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p17 p21 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4396 with r7 | l7
        ·
         obtain rfl : n = 4395 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p19 p27 rfl
        ·
         obtain rfl : n = 4396 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p7 p22 p26 rfl
     ·
      rcases Nat.lt_or_ge n 4400 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4398 with r6 | l6
       ·
        obtain rfl : n = 4397 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p3 p20 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4399 with r7 | l7
        ·
         obtain rfl : n = 4398 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p14 p31 rfl
        ·
         obtain rfl : n = 4399 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p18 p19 p24 rfl
      ·
       rcases Nat.lt_or_ge n 4401 with r6 | l6
       ·
        obtain rfl : n = 4400 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p7 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4402 with r7 | l7
        ·
         obtain rfl : n = 4401 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p21 p26 rfl
        ·
         obtain rfl : n = 4402 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p4 p8 p23 p25 rfl
    ·
     rcases Nat.lt_or_ge n 4409 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4406 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4404 with r6 | l6
       ·
        obtain rfl : n = 4403 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p14 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4405 with r7 | l7
        ·
         obtain rfl : n = 4404 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p20 p28 rfl
        ·
         obtain rfl : n = 4405 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p16 p16 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4407 with r6 | l6
       ·
        obtain rfl : n = 4406 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p15 p20 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4408 with r7 | l7
        ·
         obtain rfl : n = 4407 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p18 p19 p24 rfl
        ·
         obtain rfl : n = 4408 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p7 p13 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4412 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4410 with r6 | l6
       ·
        obtain rfl : n = 4409 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p11 p18 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4411 with r7 | l7
        ·
         obtain rfl : n = 4410 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p16 p18 p26 rfl
        ·
         obtain rfl : n = 4411 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p14 p23 p23 rfl
      ·
       rcases Nat.lt_or_ge n 4413 with r6 | l6
       ·
        obtain rfl : n = 4412 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p4 p20 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4414 with r7 | l7
        ·
         obtain rfl : n = 4413 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p14 p31 rfl
        ·
         obtain rfl : n = 4414 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p3 p15 p20 p25 rfl
   ·
    rcases Nat.lt_or_ge n 4427 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4421 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4418 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4416 with r6 | l6
       ·
        obtain rfl : n = 4415 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p8 p22 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4417 with r7 | l7
        ·
         obtain rfl : n = 4416 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p17 p27 rfl
        ·
         obtain rfl : n = 4417 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p11 p18 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4419 with r6 | l6
       ·
        obtain rfl : n = 4418 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4420 with r7 | l7
        ·
         obtain rfl : n = 4419 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p17 p20 p24 rfl
        ·
         obtain rfl : n = 4420 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p12 p13 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4424 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4422 with r6 | l6
       ·
        obtain rfl : n = 4421 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p4 p14 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4423 with r7 | l7
        ·
         obtain rfl : n = 4422 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p18 p19 p24 rfl
        ·
         obtain rfl : n = 4423 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p8 p22 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4425 with r6 | l6
       ·
        obtain rfl : n = 4424 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4426 with r7 | l7
        ·
         obtain rfl : n = 4425 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p16 p30 rfl
        ·
         obtain rfl : n = 4426 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p1 p1 p24 p25 rfl
    ·
     rcases Nat.lt_or_ge n 4433 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4430 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4428 with r6 | l6
       ·
        obtain rfl : n = 4427 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p17 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4429 with r7 | l7
        ·
         obtain rfl : n = 4428 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p12 p13 p30 rfl
        ·
         obtain rfl : n = 4429 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p23 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4431 with r6 | l6
       ·
        obtain rfl : n = 4430 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p8 p16 p17 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4432 with r7 | l7
        ·
         obtain rfl : n = 4431 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p24 p25 rfl
        ·
         obtain rfl : n = 4432 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p9 p24 p24 rfl
     ·
      rcases Nat.lt_or_ge n 4436 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4434 with r6 | l6
       ·
        obtain rfl : n = 4433 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p23 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4435 with r7 | l7
        ·
         obtain rfl : n = 4434 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p23 p26 rfl
        ·
         obtain rfl : n = 4435 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p5 p14 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4437 with r6 | l6
       ·
        obtain rfl : n = 4436 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p14 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4438 with r7 | l7
        ·
         obtain rfl : n = 4437 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p14 p29 rfl
        ·
         obtain rfl : n = 4438 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p4 p8 p22 p26 rfl

private lemma range_12 (n : ℕ) (l0 : 4439 ≤ n) (r0 : n < 4535) : Target n := by
  rcases Nat.lt_or_ge n 4487 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4463 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4451 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4445 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4442 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4440 with r6 | l6
       ·
        obtain rfl : n = 4439 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p2 p3 p24 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4441 with r7 | l7
        ·
         obtain rfl : n = 4440 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p17 p30 rfl
        ·
         obtain rfl : n = 4441 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p9 p23 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4443 with r6 | l6
       ·
        obtain rfl : n = 4442 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p23 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4444 with r7 | l7
        ·
         obtain rfl : n = 4443 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p14 p31 rfl
        ·
         obtain rfl : n = 4444 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p14 p22 p24 rfl
     ·
      rcases Nat.lt_or_ge n 4448 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4446 with r6 | l6
       ·
        obtain rfl : n = 4445 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p17 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4447 with r7 | l7
        ·
         obtain rfl : n = 4446 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p11 p21 p26 rfl
        ·
         obtain rfl : n = 4447 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p3 p24 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4449 with r6 | l6
       ·
        obtain rfl : n = 4448 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p7 p16 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4450 with r7 | l7
        ·
         obtain rfl : n = 4449 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p5 p20 p28 rfl
        ·
         obtain rfl : n = 4450 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p8 p13 p31 rfl
    ·
     rcases Nat.lt_or_ge n 4457 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4454 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4452 with r6 | l6
       ·
        obtain rfl : n = 4451 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p11 p11 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4453 with r7 | l7
        ·
         obtain rfl : n = 4452 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p7 p18 p29 rfl
        ·
         obtain rfl : n = 4453 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p17 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4455 with r6 | l6
       ·
        obtain rfl : n = 4454 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p24 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4456 with r7 | l7
        ·
         obtain rfl : n = 4455 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p16 p18 p26 rfl
        ·
         obtain rfl : n = 4456 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p9 p23 p25 rfl
     ·
      rcases Nat.lt_or_ge n 4460 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4458 with r6 | l6
       ·
        obtain rfl : n = 4457 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p4 p23 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4459 with r7 | l7
        ·
         obtain rfl : n = 4458 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p8 p13 p31 rfl
        ·
         obtain rfl : n = 4459 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p11 p11 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4461 with r6 | l6
       ·
        obtain rfl : n = 4460 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4462 with r7 | l7
        ·
         obtain rfl : n = 4461 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p19 p29 rfl
        ·
         obtain rfl : n = 4462 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p6 p14 p31 rfl
   ·
    rcases Nat.lt_or_ge n 4475 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4469 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4466 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4464 with r6 | l6
       ·
        obtain rfl : n = 4463 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p5 p7 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4465 with r7 | l7
        ·
         obtain rfl : n = 4464 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p20 p27 rfl
        ·
         obtain rfl : n = 4465 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p18 p18 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4467 with r6 | l6
       ·
        obtain rfl : n = 4466 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p19 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4468 with r7 | l7
        ·
         obtain rfl : n = 4467 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p16 p30 rfl
        ·
         obtain rfl : n = 4468 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p4 p17 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4472 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4470 with r6 | l6
       ·
        obtain rfl : n = 4469 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p22 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4471 with r7 | l7
        ·
         obtain rfl : n = 4470 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p14 p31 rfl
        ·
         obtain rfl : n = 4471 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p8 p18 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4473 with r6 | l6
       ·
        obtain rfl : n = 4472 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p11 p20 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4474 with r7 | l7
        ·
         obtain rfl : n = 4473 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p18 p18 p25 rfl
        ·
         obtain rfl : n = 4474 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p3 p19 p29 rfl
    ·
     rcases Nat.lt_or_ge n 4481 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4478 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4476 with r6 | l6
       ·
        obtain rfl : n = 4475 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p20 p20 p22 rfl
       ·
        rcases Nat.lt_or_ge n 4477 with r7 | l7
        ·
         obtain rfl : n = 4476 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p24 p25 rfl
        ·
         obtain rfl : n = 4477 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p9 p22 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4479 with r6 | l6
       ·
        obtain rfl : n = 4478 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p5 p9 p23 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4480 with r7 | l7
        ·
         obtain rfl : n = 4479 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p23 p26 rfl
        ·
         obtain rfl : n = 4480 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p17 p19 p25 rfl
     ·
      rcases Nat.lt_or_ge n 4484 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4482 with r6 | l6
       ·
        obtain rfl : n = 4481 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p5 p14 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4483 with r7 | l7
        ·
         obtain rfl : n = 4482 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p19 p29 rfl
        ·
         obtain rfl : n = 4483 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p20 p20 p22 rfl
      ·
       rcases Nat.lt_or_ge n 4485 with r6 | l6
       ·
        obtain rfl : n = 4484 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p12 p21 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4486 with r7 | l7
        ·
         obtain rfl : n = 4485 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p24 p24 rfl
        ·
         obtain rfl : n = 4486 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p2 p10 p15 p30 rfl
  ·
   rcases Nat.lt_or_ge n 4511 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4499 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4493 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4490 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4488 with r6 | l6
       ·
        obtain rfl : n = 4487 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p3 p5 p23 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4489 with r7 | l7
        ·
         obtain rfl : n = 4488 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p17 p19 p25 rfl
        ·
         obtain rfl : n = 4489 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p19 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4491 with r6 | l6
       ·
        obtain rfl : n = 4490 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p17 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4492 with r7 | l7
        ·
         obtain rfl : n = 4491 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p20 p28 rfl
        ·
         obtain rfl : n = 4492 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p1 p1 p22 p27 rfl
     ·
      rcases Nat.lt_or_ge n 4496 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4494 with r6 | l6
       ·
        obtain rfl : n = 4493 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p10 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4495 with r7 | l7
        ·
         obtain rfl : n = 4494 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p23 p25 rfl
        ·
         obtain rfl : n = 4495 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p8 p13 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4497 with r6 | l6
       ·
        obtain rfl : n = 4496 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p10 p19 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4498 with r7 | l7
        ·
         obtain rfl : n = 4497 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p22 p27 rfl
        ·
         obtain rfl : n = 4498 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p5 p17 p30 rfl
    ·
     rcases Nat.lt_or_ge n 4505 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4502 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4500 with r6 | l6
       ·
        obtain rfl : n = 4499 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p7 p20 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4501 with r7 | l7
        ·
         obtain rfl : n = 4500 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p14 p31 rfl
        ·
         obtain rfl : n = 4501 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p6 p7 p18 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4503 with r6 | l6
       ·
        obtain rfl : n = 4502 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p15 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4504 with r7 | l7
        ·
         obtain rfl : n = 4503 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p24 p25 rfl
        ·
         obtain rfl : n = 4504 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p9 p13 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4508 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4506 with r6 | l6
       ·
        obtain rfl : n = 4505 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p3 p22 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4507 with r7 | l7
        ·
         obtain rfl : n = 4506 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p23 p26 rfl
        ·
         obtain rfl : n = 4507 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p15 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4509 with r6 | l6
       ·
        obtain rfl : n = 4508 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p7 p14 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4510 with r7 | l7
        ·
         obtain rfl : n = 4509 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p10 p15 p30 rfl
        ·
         obtain rfl : n = 4510 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p3 p16 p20 p25 rfl
   ·
    rcases Nat.lt_or_ge n 4523 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4517 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4514 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4512 with r6 | l6
       ·
        obtain rfl : n = 4511 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p5 p19 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4513 with r7 | l7
        ·
         obtain rfl : n = 4512 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p14 p30 rfl
        ·
         obtain rfl : n = 4513 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p3 p22 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4515 with r6 | l6
       ·
        obtain rfl : n = 4514 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4516 with r7 | l7
        ·
         obtain rfl : n = 4515 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p15 p31 rfl
        ·
         obtain rfl : n = 4516 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p5 p8 p18 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4520 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4518 with r6 | l6
       ·
        obtain rfl : n = 4517 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p6 p17 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4519 with r7 | l7
        ·
         obtain rfl : n = 4518 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p21 p23 rfl
        ·
         obtain rfl : n = 4519 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p5 p19 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4521 with r6 | l6
       ·
        obtain rfl : n = 4520 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p22 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4522 with r7 | l7
        ·
         obtain rfl : n = 4521 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p16 p30 rfl
        ·
         obtain rfl : n = 4522 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p9 p21 p27 rfl
    ·
     rcases Nat.lt_or_ge n 4529 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4526 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4524 with r6 | l6
       ·
        obtain rfl : n = 4523 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p3 p15 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4525 with r7 | l7
        ·
         obtain rfl : n = 4524 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p5 p23 p26 rfl
        ·
         obtain rfl : n = 4525 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p9 p18 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4527 with r6 | l6
       ·
        obtain rfl : n = 4526 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p18 p21 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4528 with r7 | l7
        ·
         obtain rfl : n = 4527 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p9 p13 p31 rfl
        ·
         obtain rfl : n = 4528 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p4 p22 p27 rfl
     ·
      rcases Nat.lt_or_ge n 4532 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4530 with r6 | l6
       ·
        obtain rfl : n = 4529 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p9 p16 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4531 with r7 | l7
        ·
         obtain rfl : n = 4530 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p15 p31 rfl
        ·
         obtain rfl : n = 4531 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p10 p15 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4533 with r6 | l6
       ·
        obtain rfl : n = 4532 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p8 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4534 with r7 | l7
        ·
         obtain rfl : n = 4533 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p20 p28 rfl
        ·
         obtain rfl : n = 4534 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p2 p11 p12 p31 rfl

private lemma range_13 (n : ℕ) (l0 : 4535 ≤ n) (r0 : n < 4631) : Target n := by
  rcases Nat.lt_or_ge n 4583 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4559 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4547 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4541 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4538 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4536 with r6 | l6
       ·
        obtain rfl : n = 4535 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p4 p12 p14 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4537 with r7 | l7
        ·
         obtain rfl : n = 4536 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p22 p22 rfl
        ·
         obtain rfl : n = 4537 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p9 p21 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4539 with r6 | l6
       ·
        obtain rfl : n = 4538 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p19 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4540 with r7 | l7
        ·
         obtain rfl : n = 4539 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p10 p23 p25 rfl
        ·
         obtain rfl : n = 4540 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p17 p18 p26 rfl
     ·
      rcases Nat.lt_or_ge n 4544 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4542 with r6 | l6
       ·
        obtain rfl : n = 4541 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p24 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4543 with r7 | l7
        ·
         obtain rfl : n = 4542 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p22 p27 rfl
        ·
         obtain rfl : n = 4543 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p14 p17 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4545 with r6 | l6
       ·
        obtain rfl : n = 4544 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p23 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4546 with r7 | l7
        ·
         obtain rfl : n = 4545 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p24 p24 rfl
        ·
         obtain rfl : n = 4546 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p11 p15 p30 rfl
    ·
     rcases Nat.lt_or_ge n 4553 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4550 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4548 with r6 | l6
       ·
        obtain rfl : n = 4547 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p1 p1 p21 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4549 with r7 | l7
        ·
         obtain rfl : n = 4548 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p18 p27 rfl
        ·
         obtain rfl : n = 4549 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p7 p24 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4551 with r6 | l6
       ·
        obtain rfl : n = 4550 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p5 p22 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4552 with r7 | l7
        ·
         obtain rfl : n = 4551 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p20 p24 rfl
        ·
         obtain rfl : n = 4552 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p21 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4556 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4554 with r6 | l6
       ·
        obtain rfl : n = 4553 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p15 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4555 with r7 | l7
        ·
         obtain rfl : n = 4554 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p23 p25 rfl
        ·
         obtain rfl : n = 4555 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p7 p17 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4557 with r6 | l6
       ·
        obtain rfl : n = 4556 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p11 p19 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4558 with r7 | l7
        ·
         obtain rfl : n = 4557 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p22 p25 rfl
        ·
         obtain rfl : n = 4558 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p2 p13 p16 p29 rfl
   ·
    rcases Nat.lt_or_ge n 4571 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4565 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4562 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4560 with r6 | l6
       ·
        obtain rfl : n = 4559 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p3 p18 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4561 with r7 | l7
        ·
         obtain rfl : n = 4560 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p21 p28 rfl
        ·
         obtain rfl : n = 4561 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p15 p22 p24 rfl
      ·
       rcases Nat.lt_or_ge n 4563 with r6 | l6
       ·
        obtain rfl : n = 4562 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p11 p23 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4564 with r7 | l7
        ·
         obtain rfl : n = 4563 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p7 p17 p30 rfl
        ·
         obtain rfl : n = 4564 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p11 p19 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4568 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4566 with r6 | l6
       ·
        obtain rfl : n = 4565 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p10 p13 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4567 with r7 | l7
        ·
         obtain rfl : n = 4566 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p13 p16 p29 rfl
        ·
         obtain rfl : n = 4567 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p7 p23 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4569 with r6 | l6
       ·
        obtain rfl : n = 4568 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p3 p21 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4570 with r7 | l7
        ·
         obtain rfl : n = 4569 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p22 p27 rfl
        ·
         obtain rfl : n = 4570 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p4 p12 p20 p27 rfl
    ·
     rcases Nat.lt_or_ge n 4577 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4574 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4572 with r6 | l6
       ·
        obtain rfl : n = 4571 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p4 p15 p18 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4573 with r7 | l7
        ·
         obtain rfl : n = 4572 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p18 p30 rfl
        ·
         obtain rfl : n = 4573 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p10 p13 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4575 with r6 | l6
       ·
        obtain rfl : n = 4574 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p18 p20 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4576 with r7 | l7
        ·
         obtain rfl : n = 4575 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p21 p28 rfl
        ·
         obtain rfl : n = 4576 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p7 p19 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4580 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4578 with r6 | l6
       ·
        obtain rfl : n = 4577 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p18 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4579 with r7 | l7
        ·
         obtain rfl : n = 4578 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p19 p27 rfl
        ·
         obtain rfl : n = 4579 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p15 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4581 with r6 | l6
       ·
        obtain rfl : n = 4580 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p13 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4582 with r7 | l7
        ·
         obtain rfl : n = 4581 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p13 p16 p29 rfl
        ·
         obtain rfl : n = 4582 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p2 p10 p16 p30 rfl
  ·
   rcases Nat.lt_or_ge n 4607 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4595 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4589 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4586 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4584 with r6 | l6
       ·
        obtain rfl : n = 4583 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p2 p8 p24 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4585 with r7 | l7
        ·
         obtain rfl : n = 4584 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p7 p19 p29 rfl
        ·
         obtain rfl : n = 4585 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p18 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4587 with r6 | l6
       ·
        obtain rfl : n = 4586 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p23 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4588 with r7 | l7
        ·
         obtain rfl : n = 4587 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p20 p28 rfl
        ·
         obtain rfl : n = 4588 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p10 p13 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4592 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4590 with r6 | l6
       ·
        obtain rfl : n = 4589 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p5 p7 p23 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4591 with r7 | l7
        ·
         obtain rfl : n = 4590 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p22 p26 rfl
        ·
         obtain rfl : n = 4591 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p8 p24 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4593 with r6 | l6
       ·
        obtain rfl : n = 4592 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p6 p22 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4594 with r7 | l7
        ·
         obtain rfl : n = 4593 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p18 p30 rfl
        ·
         obtain rfl : n = 4594 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p8 p23 p26 rfl
    ·
     rcases Nat.lt_or_ge n 4601 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4598 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4596 with r6 | l6
       ·
        obtain rfl : n = 4595 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p9 p20 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4597 with r7 | l7
        ·
         obtain rfl : n = 4596 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p14 p31 rfl
        ·
         obtain rfl : n = 4597 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p5 p21 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4599 with r6 | l6
       ·
        obtain rfl : n = 4598 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p16 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4600 with r7 | l7
        ·
         obtain rfl : n = 4599 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p7 p19 p29 rfl
        ·
         obtain rfl : n = 4600 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p4 p18 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4604 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4602 with r6 | l6
       ·
        obtain rfl : n = 4601 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p14 p19 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4603 with r7 | l7
        ·
         obtain rfl : n = 4602 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p6 p15 p31 rfl
        ·
         obtain rfl : n = 4603 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p16 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4605 with r6 | l6
       ·
        obtain rfl : n = 4604 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p9 p14 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4606 with r7 | l7
        ·
         obtain rfl : n = 4605 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p21 p28 rfl
        ·
         obtain rfl : n = 4606 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p4 p8 p24 p25 rfl
   ·
    rcases Nat.lt_or_ge n 4619 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4613 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4610 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4608 with r6 | l6
       ·
        obtain rfl : n = 4607 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p7 p22 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4609 with r7 | l7
        ·
         obtain rfl : n = 4608 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p4 p18 p30 rfl
        ·
         obtain rfl : n = 4609 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p8 p23 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4611 with r6 | l6
       ·
        obtain rfl : n = 4610 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p9 p20 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4612 with r7 | l7
        ·
         obtain rfl : n = 4611 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p16 p31 rfl
        ·
         obtain rfl : n = 4612 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p18 p19 p25 rfl
     ·
      rcases Nat.lt_or_ge n 4616 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4614 with r6 | l6
       ·
        obtain rfl : n = 4613 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p1 p1 p20 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4615 with r7 | l7
        ·
         obtain rfl : n = 4614 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p6 p22 p27 rfl
        ·
         obtain rfl : n = 4615 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p7 p22 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4617 with r6 | l6
       ·
        obtain rfl : n = 4616 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p16 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4618 with r7 | l7
        ·
         obtain rfl : n = 4617 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p15 p31 rfl
        ·
         obtain rfl : n = 4618 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p2 p20 p29 rfl
    ·
     rcases Nat.lt_or_ge n 4625 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4622 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4620 with r6 | l6
       ·
        obtain rfl : n = 4619 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p3 p16 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4621 with r7 | l7
        ·
         obtain rfl : n = 4620 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p18 p19 p25 rfl
        ·
         obtain rfl : n = 4621 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p15 p20 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4623 with r6 | l6
       ·
        obtain rfl : n = 4622 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p18 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4624 with r7 | l7
        ·
         obtain rfl : n = 4623 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p4 p18 p30 rfl
        ·
         obtain rfl : n = 4624 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p6 p21 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4628 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4626 with r6 | l6
       ·
        obtain rfl : n = 4625 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p11 p13 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4627 with r7 | l7
        ·
         obtain rfl : n = 4626 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p20 p29 rfl
        ·
         obtain rfl : n = 4627 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p10 p16 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4629 with r6 | l6
       ·
        obtain rfl : n = 4628 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p12 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4630 with r7 | l7
        ·
         obtain rfl : n = 4629 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p15 p30 rfl
        ·
         obtain rfl : n = 4630 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p3 p5 p18 p30 rfl

private lemma range_14 (n : ℕ) (l0 : 4631 ≤ n) (r0 : n < 4727) : Target n := by
  rcases Nat.lt_or_ge n 4679 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4655 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4643 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4637 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4634 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4632 with r6 | l6
       ·
        obtain rfl : n = 4631 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p5 p8 p23 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4633 with r7 | l7
        ·
         obtain rfl : n = 4632 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p17 p20 p25 rfl
        ·
         obtain rfl : n = 4633 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p24 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4635 with r6 | l6
       ·
        obtain rfl : n = 4634 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p3 p20 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4636 with r7 | l7
        ·
         obtain rfl : n = 4635 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p21 p27 rfl
        ·
         obtain rfl : n = 4636 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p12 p24 p24 rfl
     ·
      rcases Nat.lt_or_ge n 4640 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4638 with r6 | l6
       ·
        obtain rfl : n = 4637 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p24 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4639 with r7 | l7
        ·
         obtain rfl : n = 4638 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p24 p26 rfl
        ·
         obtain rfl : n = 4639 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p25 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4641 with r6 | l6
       ·
        obtain rfl : n = 4640 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p23 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4642 with r7 | l7
        ·
         obtain rfl : n = 4641 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p20 p29 rfl
        ·
         obtain rfl : n = 4642 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p11 p16 p30 rfl
    ·
     rcases Nat.lt_or_ge n 4649 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4646 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4644 with r6 | l6
       ·
        obtain rfl : n = 4643 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p11 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4645 with r7 | l7
        ·
         obtain rfl : n = 4644 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p25 p25 rfl
        ·
         obtain rfl : n = 4645 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p9 p24 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4647 with r6 | l6
       ·
        obtain rfl : n = 4646 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p24 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4648 with r7 | l7
        ·
         obtain rfl : n = 4647 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p12 p19 p28 rfl
        ·
         obtain rfl : n = 4648 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p5 p16 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4652 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4650 with r6 | l6
       ·
        obtain rfl : n = 4649 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p6 p18 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4651 with r7 | l7
        ·
         obtain rfl : n = 4650 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p16 p29 rfl
        ·
         obtain rfl : n = 4651 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p9 p17 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4653 with r6 | l6
       ·
        obtain rfl : n = 4652 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p25 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4654 with r7 | l7
        ·
         obtain rfl : n = 4653 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p7 p14 p17 p28 rfl
        ·
         obtain rfl : n = 4654 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p3 p3 p24 p26 rfl
   ·
    rcases Nat.lt_or_ge n 4667 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4661 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4658 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4656 with r6 | l6
       ·
        obtain rfl : n = 4655 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p4 p17 p20 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4657 with r7 | l7
        ·
         obtain rfl : n = 4656 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p16 p31 rfl
        ·
         obtain rfl : n = 4657 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p10 p14 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4659 with r6 | l6
       ·
        obtain rfl : n = 4658 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p14 p16 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4660 with r7 | l7
        ·
         obtain rfl : n = 4659 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p15 p31 rfl
        ·
         obtain rfl : n = 4660 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p15 p17 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4664 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4662 with r6 | l6
       ·
        obtain rfl : n = 4661 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p4 p24 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4663 with r7 | l7
        ·
         obtain rfl : n = 4662 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p7 p21 p28 rfl
        ·
         obtain rfl : n = 4663 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p23 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4665 with r6 | l6
       ·
        obtain rfl : n = 4664 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p4 p20 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4666 with r7 | l7
        ·
         obtain rfl : n = 4665 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p19 p21 p23 rfl
        ·
         obtain rfl : n = 4666 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p7 p11 p19 p28 rfl
    ·
     rcases Nat.lt_or_ge n 4673 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4670 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4668 with r6 | l6
       ·
        obtain rfl : n = 4667 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p4 p25 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4669 with r7 | l7
        ·
         obtain rfl : n = 4668 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p23 p27 rfl
        ·
         obtain rfl : n = 4669 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p4 p24 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4671 with r6 | l6
       ·
        obtain rfl : n = 4670 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p7 p21 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4672 with r7 | l7
        ·
         obtain rfl : n = 4671 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p15 p29 rfl
        ·
         obtain rfl : n = 4672 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p9 p19 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4676 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4674 with r6 | l6
       ·
        obtain rfl : n = 4673 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p12 p22 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4675 with r7 | l7
        ·
         obtain rfl : n = 4674 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p9 p17 p30 rfl
        ·
         obtain rfl : n = 4675 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p16 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4677 with r6 | l6
       ·
        obtain rfl : n = 4676 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p23 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4678 with r7 | l7
        ·
         obtain rfl : n = 4677 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p17 p20 p25 rfl
        ·
         obtain rfl : n = 4678 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p14 p16 p20 p23 rfl
  ·
   rcases Nat.lt_or_ge n 4703 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4691 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4685 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4682 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4680 with r6 | l6
       ·
        obtain rfl : n = 4679 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p3 p15 p15 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4681 with r7 | l7
        ·
         obtain rfl : n = 4680 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p9 p19 p29 rfl
        ·
         obtain rfl : n = 4681 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p12 p22 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4683 with r6 | l6
       ·
        obtain rfl : n = 4682 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p8 p15 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4684 with r7 | l7
        ·
         obtain rfl : n = 4683 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p24 p26 rfl
        ·
         obtain rfl : n = 4684 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p3 p23 p27 rfl
     ·
      rcases Nat.lt_or_ge n 4688 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4686 with r6 | l6
       ·
        obtain rfl : n = 4685 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p7 p21 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4687 with r7 | l7
        ·
         obtain rfl : n = 4686 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p5 p20 p29 rfl
        ·
         obtain rfl : n = 4687 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p7 p18 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4689 with r6 | l6
       ·
        obtain rfl : n = 4688 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p13 p17 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4690 with r7 | l7
        ·
         obtain rfl : n = 4689 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p25 p25 rfl
        ·
         obtain rfl : n = 4690 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p6 p20 p29 rfl
    ·
     rcases Nat.lt_or_ge n 4697 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4694 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4692 with r6 | l6
       ·
        obtain rfl : n = 4691 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p4 p23 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4693 with r7 | l7
        ·
         obtain rfl : n = 4692 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p7 p10 p16 p30 rfl
        ·
         obtain rfl : n = 4693 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p5 p16 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4695 with r6 | l6
       ·
        obtain rfl : n = 4694 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p15 p15 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4696 with r7 | l7
        ·
         obtain rfl : n = 4695 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p14 p30 rfl
        ·
         obtain rfl : n = 4696 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p13 p17 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4700 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4698 with r6 | l6
       ·
        obtain rfl : n = 4697 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p5 p25 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4699 with r7 | l7
        ·
         obtain rfl : n = 4698 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p24 p25 rfl
        ·
         obtain rfl : n = 4699 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p4 p23 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4701 with r6 | l6
       ·
        obtain rfl : n = 4700 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p12 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4702 with r7 | l7
        ·
         obtain rfl : n = 4701 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p23 p26 rfl
        ·
         obtain rfl : n = 4702 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p5 p10 p14 p31 rfl
   ·
    rcases Nat.lt_or_ge n 4715 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4709 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4706 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4704 with r6 | l6
       ·
        obtain rfl : n = 4703 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p9 p22 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4705 with r7 | l7
        ·
         obtain rfl : n = 4704 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p21 p28 rfl
        ·
         obtain rfl : n = 4705 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p15 p17 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4707 with r6 | l6
       ·
        obtain rfl : n = 4706 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p10 p24 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4708 with r7 | l7
        ·
         obtain rfl : n = 4707 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p22 p23 rfl
        ·
         obtain rfl : n = 4708 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p11 p20 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4712 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4710 with r6 | l6
       ·
        obtain rfl : n = 4709 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p16 p20 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4711 with r7 | l7
        ·
         obtain rfl : n = 4710 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p24 p26 rfl
        ·
         obtain rfl : n = 4711 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p9 p22 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4713 with r6 | l6
       ·
        obtain rfl : n = 4712 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p10 p17 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4714 with r7 | l7
        ·
         obtain rfl : n = 4713 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p23 p27 rfl
        ·
         obtain rfl : n = 4714 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p4 p4 p23 p27 rfl
    ·
     rcases Nat.lt_or_ge n 4721 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4718 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4716 with r6 | l6
       ·
        obtain rfl : n = 4715 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p18 p22 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4717 with r7 | l7
        ·
         obtain rfl : n = 4716 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p25 p25 rfl
        ·
         obtain rfl : n = 4717 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p11 p14 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4719 with r6 | l6
       ·
        obtain rfl : n = 4718 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p12 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4720 with r7 | l7
        ·
         obtain rfl : n = 4719 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p19 p30 rfl
        ·
         obtain rfl : n = 4720 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p13 p15 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4724 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4722 with r6 | l6
       ·
        obtain rfl : n = 4721 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p5 p23 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4723 with r7 | l7
        ·
         obtain rfl : n = 4722 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p21 p24 rfl
        ·
         obtain rfl : n = 4723 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p6 p9 p17 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4725 with r6 | l6
       ·
        obtain rfl : n = 4724 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p2 p19 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4726 with r7 | l7
        ·
         obtain rfl : n = 4725 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p16 p30 rfl
        ·
         obtain rfl : n = 4726 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p3 p12 p21 p27 rfl

private lemma range_15 (n : ℕ) (l0 : 4727 ≤ n) (r0 : n < 4823) : Target n := by
  rcases Nat.lt_or_ge n 4775 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4751 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4739 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4733 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4730 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4728 with r6 | l6
       ·
        obtain rfl : n = 4727 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p3 p13 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4729 with r7 | l7
        ·
         obtain rfl : n = 4728 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p17 p31 rfl
        ·
         obtain rfl : n = 4729 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p8 p18 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4731 with r6 | l6
       ·
        obtain rfl : n = 4730 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p13 p19 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4732 with r7 | l7
        ·
         obtain rfl : n = 4731 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p11 p20 p28 rfl
        ·
         obtain rfl : n = 4732 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p3 p19 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4736 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4734 with r6 | l6
       ·
        obtain rfl : n = 4733 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p17 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4735 with r7 | l7
        ·
         obtain rfl : n = 4734 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p5 p25 p25 rfl
        ·
         obtain rfl : n = 4735 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p10 p17 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4737 with r6 | l6
       ·
        obtain rfl : n = 4736 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p22 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4738 with r7 | l7
        ·
         obtain rfl : n = 4737 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p8 p18 p30 rfl
        ·
         obtain rfl : n = 4738 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p13 p19 p28 rfl
    ·
     rcases Nat.lt_or_ge n 4745 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4742 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4740 with r6 | l6
       ·
        obtain rfl : n = 4739 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p4 p6 p25 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4741 with r7 | l7
        ·
         obtain rfl : n = 4740 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p23 p27 rfl
        ·
         obtain rfl : n = 4741 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p22 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4743 with r6 | l6
       ·
        obtain rfl : n = 4742 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p13 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4744 with r7 | l7
        ·
         obtain rfl : n = 4743 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p13 p15 p30 rfl
        ·
         obtain rfl : n = 4744 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p6 p9 p19 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4748 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4746 with r6 | l6
       ·
        obtain rfl : n = 4745 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p18 p21 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4747 with r7 | l7
        ·
         obtain rfl : n = 4746 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p17 p23 p23 rfl
        ·
         obtain rfl : n = 4747 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p4 p19 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4749 with r6 | l6
       ·
        obtain rfl : n = 4748 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p24 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4750 with r7 | l7
        ·
         obtain rfl : n = 4749 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p22 p28 rfl
        ·
         obtain rfl : n = 4750 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p7 p9 p23 p26 rfl
   ·
    rcases Nat.lt_or_ge n 4763 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4757 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4754 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4752 with r6 | l6
       ·
        obtain rfl : n = 4751 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p4 p7 p20 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4753 with r7 | l7
        ·
         obtain rfl : n = 4752 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p8 p18 p30 rfl
        ·
         obtain rfl : n = 4753 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p13 p19 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4755 with r6 | l6
       ·
        obtain rfl : n = 4754 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p25 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4756 with r7 | l7
        ·
         obtain rfl : n = 4755 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p16 p31 rfl
        ·
         obtain rfl : n = 4756 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p4 p17 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4760 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4758 with r6 | l6
       ·
        obtain rfl : n = 4757 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p3 p22 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4759 with r7 | l7
        ·
         obtain rfl : n = 4758 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p21 p28 rfl
        ·
         obtain rfl : n = 4759 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p19 p19 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4761 with r6 | l6
       ·
        obtain rfl : n = 4760 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p13 p17 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4762 with r7 | l7
        ·
         obtain rfl : n = 4761 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p11 p23 p26 rfl
        ·
         obtain rfl : n = 4762 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p7 p25 p25 rfl
    ·
     rcases Nat.lt_or_ge n 4769 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4766 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4764 with r6 | l6
       ·
        obtain rfl : n = 4763 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p8 p16 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4765 with r7 | l7
        ·
         obtain rfl : n = 4764 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p22 p28 rfl
        ·
         obtain rfl : n = 4765 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p13 p15 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4767 with r6 | l6
       ·
        obtain rfl : n = 4766 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p15 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4768 with r7 | l7
        ·
         obtain rfl : n = 4767 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p15 p16 p29 rfl
        ·
         obtain rfl : n = 4768 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p8 p16 p23 p23 rfl
     ·
      rcases Nat.lt_or_ge n 4772 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4770 with r6 | l6
       ·
        obtain rfl : n = 4769 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p5 p19 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4771 with r7 | l7
        ·
         obtain rfl : n = 4770 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p20 p29 rfl
        ·
         obtain rfl : n = 4771 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p7 p24 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4773 with r6 | l6
       ·
        obtain rfl : n = 4772 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p11 p17 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4774 with r7 | l7
        ·
         obtain rfl : n = 4773 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p7 p20 p29 rfl
        ·
         obtain rfl : n = 4774 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p2 p10 p15 p31 rfl
  ·
   rcases Nat.lt_or_ge n 4799 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4787 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4781 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4778 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4776 with r6 | l6
       ·
        obtain rfl : n = 4775 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p3 p15 p16 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4777 with r7 | l7
        ·
         obtain rfl : n = 4776 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p8 p21 p28 rfl
        ·
         obtain rfl : n = 4777 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p5 p19 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4779 with r6 | l6
       ·
        obtain rfl : n = 4778 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p17 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4780 with r7 | l7
        ·
         obtain rfl : n = 4779 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p17 p22 p24 rfl
        ·
         obtain rfl : n = 4780 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p14 p17 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4784 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4782 with r6 | l6
       ·
        obtain rfl : n = 4781 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p9 p21 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4783 with r7 | l7
        ·
         obtain rfl : n = 4782 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p10 p15 p31 rfl
        ·
         obtain rfl : n = 4783 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p9 p18 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4785 with r6 | l6
       ·
        obtain rfl : n = 4784 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p1 p1 p21 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4786 with r7 | l7
        ·
         obtain rfl : n = 4785 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p6 p23 p27 rfl
        ·
         obtain rfl : n = 4786 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p5 p22 p28 rfl
    ·
     rcases Nat.lt_or_ge n 4793 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4790 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4788 with r6 | l6
       ·
        obtain rfl : n = 4787 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p17 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4789 with r7 | l7
        ·
         obtain rfl : n = 4788 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p14 p17 p29 rfl
        ·
         obtain rfl : n = 4789 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p2 p21 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4791 with r6 | l6
       ·
        obtain rfl : n = 4790 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p24 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4792 with r7 | l7
        ·
         obtain rfl : n = 4791 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p20 p28 rfl
        ·
         obtain rfl : n = 4792 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p15 p18 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4796 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4794 with r6 | l6
       ·
        obtain rfl : n = 4793 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p11 p19 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4795 with r7 | l7
        ·
         obtain rfl : n = 4794 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p22 p28 rfl
        ·
         obtain rfl : n = 4795 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p11 p17 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4797 with r6 | l6
       ·
        obtain rfl : n = 4796 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p6 p19 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4798 with r7 | l7
        ·
         obtain rfl : n = 4797 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p21 p29 rfl
        ·
         obtain rfl : n = 4798 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p3 p8 p24 p26 rfl
   ·
    rcases Nat.lt_or_ge n 4811 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4805 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4802 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4800 with r6 | l6
       ·
        obtain rfl : n = 4799 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p13 p13 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4801 with r7 | l7
        ·
         obtain rfl : n = 4800 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p12 p14 p31 rfl
        ·
         obtain rfl : n = 4801 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p11 p19 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4803 with r6 | l6
       ·
        obtain rfl : n = 4802 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p17 p22 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4804 with r7 | l7
        ·
         obtain rfl : n = 4803 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p17 p21 p25 rfl
        ·
         obtain rfl : n = 4804 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p6 p19 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4808 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4806 with r6 | l6
       ·
        obtain rfl : n = 4805 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p6 p17 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4807 with r7 | l7
        ·
         obtain rfl : n = 4806 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p9 p18 p30 rfl
        ·
         obtain rfl : n = 4807 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p13 p13 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4809 with r6 | l6
       ·
        obtain rfl : n = 4808 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p12 p14 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4810 with r7 | l7
        ·
         obtain rfl : n = 4809 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p16 p31 rfl
        ·
         obtain rfl : n = 4810 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p10 p14 p17 p28 rfl
    ·
     rcases Nat.lt_or_ge n 4817 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4814 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4812 with r6 | l6
       ·
        obtain rfl : n = 4811 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p14 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4813 with r7 | l7
        ·
         obtain rfl : n = 4812 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p21 p29 rfl
        ·
         obtain rfl : n = 4813 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p22 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4815 with r6 | l6
       ·
        obtain rfl : n = 4814 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p12 p20 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4816 with r7 | l7
        ·
         obtain rfl : n = 4815 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p15 p18 p28 rfl
        ·
         obtain rfl : n = 4816 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p13 p16 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4820 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4818 with r6 | l6
       ·
        obtain rfl : n = 4817 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p20 p21 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4819 with r7 | l7
        ·
         obtain rfl : n = 4818 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p17 p23 p23 rfl
        ·
         obtain rfl : n = 4819 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p10 p21 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4821 with r6 | l6
       ·
        obtain rfl : n = 4820 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p23 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4822 with r7 | l7
        ·
         obtain rfl : n = 4821 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p22 p28 rfl
        ·
         obtain rfl : n = 4822 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p2 p14 p19 p28 rfl

private lemma range_16 (n : ℕ) (l0 : 4823 ≤ n) (r0 : n < 4919) : Target n := by
  rcases Nat.lt_or_ge n 4871 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4847 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4835 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4829 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4826 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4824 with r6 | l6
       ·
        obtain rfl : n = 4823 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p4 p12 p14 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4825 with r7 | l7
        ·
         obtain rfl : n = 4824 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p20 p29 rfl
        ·
         obtain rfl : n = 4825 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p20 p21 p23 rfl
      ·
       rcases Nat.lt_or_ge n 4827 with r6 | l6
       ·
        obtain rfl : n = 4826 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p4 p17 p21 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4828 with r7 | l7
        ·
         obtain rfl : n = 4827 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p10 p21 p28 rfl
        ·
         obtain rfl : n = 4828 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p8 p23 p27 rfl
     ·
      rcases Nat.lt_or_ge n 4832 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4830 with r6 | l6
       ·
        obtain rfl : n = 4829 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p5 p15 p21 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4831 with r7 | l7
        ·
         obtain rfl : n = 4830 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p14 p19 p28 rfl
        ·
         obtain rfl : n = 4831 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p5 p22 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4833 with r6 | l6
       ·
        obtain rfl : n = 4832 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p9 p20 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4834 with r7 | l7
        ·
         obtain rfl : n = 4833 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p11 p23 p26 rfl
        ·
         obtain rfl : n = 4834 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p5 p21 p29 rfl
    ·
     rcases Nat.lt_or_ge n 4841 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4838 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4836 with r6 | l6
       ·
        obtain rfl : n = 4835 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p20 p22 p22 rfl
       ·
        rcases Nat.lt_or_ge n 4837 with r7 | l7
        ·
         obtain rfl : n = 4836 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p6 p22 p28 rfl
        ·
         obtain rfl : n = 4837 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p5 p15 p18 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4839 with r6 | l6
       ·
        obtain rfl : n = 4838 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p5 p11 p19 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4840 with r7 | l7
        ·
         obtain rfl : n = 4839 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p17 p20 p26 rfl
        ·
         obtain rfl : n = 4840 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p20 p21 p23 rfl
     ·
      rcases Nat.lt_or_ge n 4844 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4842 with r6 | l6
       ·
        obtain rfl : n = 4841 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p12 p24 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4843 with r7 | l7
        ·
         obtain rfl : n = 4842 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p5 p21 p29 rfl
        ·
         obtain rfl : n = 4843 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p7 p17 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4845 with r6 | l6
       ·
        obtain rfl : n = 4844 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p24 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4846 with r7 | l7
        ·
         obtain rfl : n = 4845 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p14 p19 p28 rfl
        ·
         obtain rfl : n = 4846 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p1 p1 p25 p26 rfl
   ·
    rcases Nat.lt_or_ge n 4859 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4853 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4850 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4848 with r6 | l6
       ·
        obtain rfl : n = 4847 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p15 p20 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4849 with r7 | l7
        ·
         obtain rfl : n = 4848 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p17 p21 p25 rfl
        ·
         obtain rfl : n = 4849 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p12 p24 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4851 with r6 | l6
       ·
        obtain rfl : n = 4850 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p9 p25 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4852 with r7 | l7
        ·
         obtain rfl : n = 4851 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p25 p26 rfl
        ·
         obtain rfl : n = 4852 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p9 p24 p26 rfl
     ·
      rcases Nat.lt_or_ge n 4856 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4854 with r6 | l6
       ·
        obtain rfl : n = 4853 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p8 p10 p23 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4855 with r7 | l7
        ·
         obtain rfl : n = 4854 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p19 p22 p23 rfl
        ·
         obtain rfl : n = 4855 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p12 p17 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4857 with r6 | l6
       ·
        obtain rfl : n = 4856 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p14 p22 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4858 with r7 | l7
        ·
         obtain rfl : n = 4857 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p5 p21 p29 rfl
        ·
         obtain rfl : n = 4858 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p9 p25 p25 rfl
    ·
     rcases Nat.lt_or_ge n 4865 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4862 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4860 with r6 | l6
       ·
        obtain rfl : n = 4859 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p3 p25 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4861 with r7 | l7
        ·
         obtain rfl : n = 4860 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p18 p31 rfl
        ·
         obtain rfl : n = 4861 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p6 p21 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4863 with r6 | l6
       ·
        obtain rfl : n = 4862 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p16 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4864 with r7 | l7
        ·
         obtain rfl : n = 4863 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p16 p16 p29 rfl
        ·
         obtain rfl : n = 4864 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p14 p22 p26 rfl
     ·
      rcases Nat.lt_or_ge n 4868 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4866 with r6 | l6
       ·
        obtain rfl : n = 4865 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p2 p18 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4867 with r7 | l7
        ·
         obtain rfl : n = 4866 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p7 p17 p31 rfl
        ·
         obtain rfl : n = 4867 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p1 p1 p24 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4869 with r6 | l6
       ·
        obtain rfl : n = 4868 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p6 p19 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4870 with r7 | l7
        ·
         obtain rfl : n = 4869 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p19 p21 p24 rfl
        ·
         obtain rfl : n = 4870 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p2 p10 p16 p31 rfl
  ·
   rcases Nat.lt_or_ge n 4895 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4883 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4877 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4874 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4872 with r6 | l6
       ·
        obtain rfl : n = 4871 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p1 p1 p20 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4873 with r7 | l7
        ·
         obtain rfl : n = 4872 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p24 p27 rfl
        ·
         obtain rfl : n = 4873 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p3 p18 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4875 with r6 | l6
       ·
        obtain rfl : n = 4874 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p4 p25 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4876 with r7 | l7
        ·
         obtain rfl : n = 4875 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p17 p21 p25 rfl
        ·
         obtain rfl : n = 4876 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p20 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4880 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4878 with r6 | l6
       ·
        obtain rfl : n = 4877 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p19 p21 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4879 with r7 | l7
        ·
         obtain rfl : n = 4878 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p18 p23 p23 rfl
        ·
         obtain rfl : n = 4879 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p11 p21 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4881 with r6 | l6
       ·
        obtain rfl : n = 4880 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p3 p24 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4882 with r7 | l7
        ·
         obtain rfl : n = 4881 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p3 p18 p31 rfl
        ·
         obtain rfl : n = 4882 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p13 p20 p28 rfl
    ·
     rcases Nat.lt_or_ge n 4889 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4886 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4884 with r6 | l6
       ·
        obtain rfl : n = 4883 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p6 p14 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4885 with r7 | l7
        ·
         obtain rfl : n = 4884 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p3 p20 p30 rfl
        ·
         obtain rfl : n = 4885 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p8 p17 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4887 with r6 | l6
       ·
        obtain rfl : n = 4886 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p17 p17 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4888 with r7 | l7
        ·
         obtain rfl : n = 4887 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p11 p21 p28 rfl
        ·
         obtain rfl : n = 4888 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p4 p18 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4892 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4890 with r6 | l6
       ·
        obtain rfl : n = 4889 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p5 p9 p24 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4891 with r7 | l7
        ·
         obtain rfl : n = 4890 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p13 p20 p28 rfl
        ·
         obtain rfl : n = 4891 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p13 p14 p31 rfl
      ·
       rcases Nat.lt_or_ge n 4893 with r6 | l6
       ·
        obtain rfl : n = 4892 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p3 p20 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4894 with r7 | l7
        ·
         obtain rfl : n = 4893 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p8 p22 p28 rfl
        ·
         obtain rfl : n = 4894 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p3 p17 p17 p28 rfl
   ·
    rcases Nat.lt_or_ge n 4907 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4901 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4898 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4896 with r6 | l6
       ·
        obtain rfl : n = 4895 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p4 p24 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4897 with r7 | l7
        ·
         obtain rfl : n = 4896 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p25 p26 rfl
        ·
         obtain rfl : n = 4897 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p2 p15 p17 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4899 with r6 | l6
       ·
        obtain rfl : n = 4898 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p8 p17 p23 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4900 with r7 | l7
        ·
         obtain rfl : n = 4899 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p4 p20 p30 rfl
        ·
         obtain rfl : n = 4900 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p5 p12 p17 p30 rfl
     ·
      rcases Nat.lt_or_ge n 4904 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4902 with r6 | l6
       ·
        obtain rfl : n = 4901 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p14 p21 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4903 with r7 | l7
        ·
         obtain rfl : n = 4902 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p11 p21 p28 rfl
        ·
         obtain rfl : n = 4903 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p4 p24 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4905 with r6 | l6
       ·
        obtain rfl : n = 4904 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p11 p18 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4906 with r7 | l7
        ·
         obtain rfl : n = 4905 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p24 p26 rfl
        ·
         obtain rfl : n = 4906 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p18 p18 p27 rfl
    ·
     rcases Nat.lt_or_ge n 4913 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4910 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4908 with r6 | l6
       ·
        obtain rfl : n = 4907 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p1 p1 p23 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4909 with r7 | l7
        ·
         obtain rfl : n = 4908 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p16 p30 rfl
        ·
         obtain rfl : n = 4909 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p14 p21 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4911 with r6 | l6
       ·
        obtain rfl : n = 4910 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p18 p31 rfl
       ·
        rcases Nat.lt_or_ge n 4912 with r7 | l7
        ·
         obtain rfl : n = 4911 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p10 p25 p25 rfl
        ·
         obtain rfl : n = 4912 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p2 p23 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4916 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4914 with r6 | l6
       ·
        obtain rfl : n = 4913 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p10 p24 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4915 with r7 | l7
        ·
         obtain rfl : n = 4914 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p18 p18 p27 rfl
        ·
         obtain rfl : n = 4915 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p12 p22 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4917 with r6 | l6
       ·
        obtain rfl : n = 4916 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p14 p16 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4918 with r7 | l7
        ·
         obtain rfl : n = 4917 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p5 p24 p27 rfl
        ·
         obtain rfl : n = 4918 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p3 p5 p18 p31 rfl

private lemma range_17 (n : ℕ) (l0 : 4919 ≤ n) (r0 : n < 5001) : Target n := by
  rcases Nat.lt_or_ge n 4960 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 4939 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4929 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4924 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4921 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4920 with r6 | l6
       ·
        obtain rfl : n = 4919 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l0
        exact mk_wit p3 p10 p25 p25 rfl
       ·
        obtain rfl : n = 4920 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p3 p23 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4922 with r6 | l6
       ·
        obtain rfl : n = 4921 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p20 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4923 with r7 | l7
        ·
         obtain rfl : n = 4922 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p4 p20 p30 rfl
        ·
         obtain rfl : n = 4923 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p6 p25 p26 rfl
     ·
      rcases Nat.lt_or_ge n 4926 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4925 with r6 | l6
       ·
        obtain rfl : n = 4924 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p14 p21 p27 rfl
       ·
        obtain rfl : n = 4925 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p3 p5 p24 p27 rfl
      ·
       rcases Nat.lt_or_ge n 4927 with r6 | l6
       ·
        obtain rfl : n = 4926 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p6 p19 p22 p23 rfl
       ·
        rcases Nat.lt_or_ge n 4928 with r7 | l7
        ·
         obtain rfl : n = 4927 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p11 p18 p30 rfl
        ·
         obtain rfl : n = 4928 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p15 p24 p24 rfl
    ·
     rcases Nat.lt_or_ge n 4934 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4931 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4930 with r6 | l6
       ·
        obtain rfl : n = 4929 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p2 p15 p15 p30 rfl
       ·
        obtain rfl : n = 4930 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p9 p19 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4932 with r6 | l6
       ·
        obtain rfl : n = 4931 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p6 p25 p26 rfl
       ·
        rcases Nat.lt_or_ge n 4933 with r7 | l7
        ·
         obtain rfl : n = 4932 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p13 p24 p25 rfl
        ·
         obtain rfl : n = 4933 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p5 p18 p31 rfl
     ·
      rcases Nat.lt_or_ge n 4936 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4935 with r6 | l6
       ·
        obtain rfl : n = 4934 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p10 p25 p25 rfl
       ·
        obtain rfl : n = 4935 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p4 p23 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4937 with r6 | l6
       ·
        obtain rfl : n = 4936 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p15 p24 p24 rfl
       ·
        rcases Nat.lt_or_ge n 4938 with r7 | l7
        ·
         obtain rfl : n = 4937 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p6 p18 p31 rfl
        ·
         obtain rfl : n = 4938 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p3 p9 p19 p30 rfl
   ·
    rcases Nat.lt_or_ge n 4949 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4944 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4941 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4940 with r6 | l6
       ·
        obtain rfl : n = 4939 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p2 p9 p17 p31 rfl
       ·
        obtain rfl : n = 4940 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p3 p13 p24 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4942 with r6 | l6
       ·
        obtain rfl : n = 4941 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p8 p21 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4943 with r7 | l7
        ·
         obtain rfl : n = 4942 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p5 p15 p17 p29 rfl
        ·
         obtain rfl : n = 4943 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p16 p20 p27 rfl
     ·
      rcases Nat.lt_or_ge n 4946 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4945 with r6 | l6
       ·
        obtain rfl : n = 4944 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p6 p24 p27 rfl
       ·
        obtain rfl : n = 4945 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p11 p20 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4947 with r6 | l6
       ·
        obtain rfl : n = 4946 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p13 p17 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4948 with r7 | l7
        ·
         obtain rfl : n = 4947 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p9 p22 p28 rfl
        ·
         obtain rfl : n = 4948 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p2 p6 p20 p30 rfl
    ·
     rcases Nat.lt_or_ge n 4954 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4951 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4950 with r6 | l6
       ·
        obtain rfl : n = 4949 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p8 p21 p29 rfl
       ·
        obtain rfl : n = 4950 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p17 p23 p24 rfl
      ·
       rcases Nat.lt_or_ge n 4952 with r6 | l6
       ·
        obtain rfl : n = 4951 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p3 p16 p20 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4953 with r7 | l7
        ·
         obtain rfl : n = 4952 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p6 p24 p27 rfl
        ·
         obtain rfl : n = 4953 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p11 p20 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4957 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4955 with r6 | l6
       ·
        obtain rfl : n = 4954 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p3 p13 p17 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4956 with r7 | l7
        ·
         obtain rfl : n = 4955 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p9 p22 p28 rfl
        ·
         obtain rfl : n = 4956 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p3 p6 p20 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4958 with r6 | l6
       ·
        obtain rfl : n = 4957 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p5 p23 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4959 with r7 | l7
        ·
         obtain rfl : n = 4958 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p17 p23 p24 rfl
        ·
         obtain rfl : n = 4959 := Nat.le_antisymm (Nat.lt_succ_iff.mp r1) l7
         exact mk_wit p11 p17 p20 p25 rfl
  ·
   rcases Nat.lt_or_ge n 4980 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4970 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4965 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4962 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4961 with r6 | l6
       ·
        obtain rfl : n = 4960 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l1
        exact mk_wit p4 p6 p18 p31 rfl
       ·
        obtain rfl : n = 4961 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p7 p25 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4963 with r6 | l6
       ·
        obtain rfl : n = 4962 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p12 p21 p28 rfl
       ·
        rcases Nat.lt_or_ge n 4964 with r7 | l7
        ·
         obtain rfl : n = 4963 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p6 p13 p14 p31 rfl
        ·
         obtain rfl : n = 4964 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p4 p8 p21 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4967 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4966 with r6 | l6
       ·
        obtain rfl : n = 4965 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p11 p24 p26 rfl
       ·
        obtain rfl : n = 4966 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p19 p19 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4968 with r6 | l6
       ·
        obtain rfl : n = 4967 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p13 p19 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4969 with r7 | l7
        ·
         obtain rfl : n = 4968 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p4 p11 p20 p29 rfl
        ·
         obtain rfl : n = 4969 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p3 p7 p25 p26 rfl
    ·
     rcases Nat.lt_or_ge n 4975 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4972 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4971 with r6 | l6
       ·
        obtain rfl : n = 4970 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p12 p21 p28 rfl
       ·
        obtain rfl : n = 4971 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p11 p25 p25 rfl
      ·
       rcases Nat.lt_or_ge n 4973 with r6 | l6
       ·
        obtain rfl : n = 4972 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p7 p16 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4974 with r7 | l7
        ·
         obtain rfl : n = 4973 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p1 p1 p22 p29 rfl
        ·
         obtain rfl : n = 4974 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p14 p20 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4977 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4976 with r6 | l6
       ·
        obtain rfl : n = 4975 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p7 p18 p31 rfl
       ·
        obtain rfl : n = 4976 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p6 p11 p18 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4978 with r6 | l6
       ·
        obtain rfl : n = 4977 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p5 p13 p24 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4979 with r7 | l7
        ·
         obtain rfl : n = 4978 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p2 p22 p29 rfl
        ·
         obtain rfl : n = 4979 := Nat.le_antisymm (Nat.lt_succ_iff.mp r2) l7
         exact mk_wit p3 p11 p25 p25 rfl
   ·
    rcases Nat.lt_or_ge n 4990 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4985 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4982 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4981 with r6 | l6
       ·
        obtain rfl : n = 4980 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l2
        exact mk_wit p4 p5 p23 p28 rfl
       ·
        obtain rfl : n = 4981 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p3 p15 p22 p26 rfl
      ·
       rcases Nat.lt_or_ge n 4983 with r6 | l6
       ·
        obtain rfl : n = 4982 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p7 p24 p27 rfl
       ·
        rcases Nat.lt_or_ge n 4984 with r7 | l7
        ·
         obtain rfl : n = 4983 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p14 p14 p31 rfl
        ·
         obtain rfl : n = 4984 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p2 p6 p23 p28 rfl
     ·
      rcases Nat.lt_or_ge n 4987 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4986 with r6 | l6
       ·
        obtain rfl : n = 4985 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p4 p12 p21 p28 rfl
       ·
        obtain rfl : n = 4986 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p3 p22 p29 rfl
      ·
       rcases Nat.lt_or_ge n 4988 with r6 | l6
       ·
        obtain rfl : n = 4987 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p12 p18 p30 rfl
       ·
        rcases Nat.lt_or_ge n 4989 with r7 | l7
        ·
         obtain rfl : n = 4988 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p21 p21 p23 rfl
        ·
         obtain rfl : n = 4989 := Nat.le_antisymm (Nat.lt_succ_iff.mp r3) l7
         exact mk_wit p4 p19 p19 p26 rfl
    ·
     rcases Nat.lt_or_ge n 4995 with r4 | l4
     ·
      rcases Nat.lt_or_ge n 4992 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4991 with r6 | l6
       ·
        obtain rfl : n = 4990 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l3
        exact mk_wit p3 p7 p24 p27 rfl
       ·
        obtain rfl : n = 4991 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l6
        exact mk_wit p2 p10 p19 p30 rfl
      ·
       rcases Nat.lt_or_ge n 4993 with r6 | l6
       ·
        obtain rfl : n = 4992 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p17 p22 p25 rfl
       ·
        rcases Nat.lt_or_ge n 4994 with r7 | l7
        ·
         obtain rfl : n = 4993 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p2 p16 p17 p29 rfl
        ·
         obtain rfl : n = 4994 := Nat.le_antisymm (Nat.lt_succ_iff.mp r4) l7
         exact mk_wit p3 p3 p22 p29 rfl
     ·
      rcases Nat.lt_or_ge n 4998 with r5 | l5
      ·
       rcases Nat.lt_or_ge n 4996 with r6 | l6
       ·
        obtain rfl : n = 4995 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l4
        exact mk_wit p2 p9 p21 p29 rfl
       ·
        rcases Nat.lt_or_ge n 4997 with r7 | l7
        ·
         obtain rfl : n = 4996 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p21 p21 p23 rfl
        ·
         obtain rfl : n = 4997 := Nat.le_antisymm (Nat.lt_succ_iff.mp r5) l7
         exact mk_wit p4 p14 p20 p28 rfl
      ·
       rcases Nat.lt_or_ge n 4999 with r6 | l6
       ·
        obtain rfl : n = 4998 := Nat.le_antisymm (Nat.lt_succ_iff.mp r6) l5
        exact mk_wit p2 p13 p22 p27 rfl
       ·
        rcases Nat.lt_or_ge n 5000 with r7 | l7
        ·
         obtain rfl : n = 4999 := Nat.le_antisymm (Nat.lt_succ_iff.mp r7) l6
         exact mk_wit p3 p10 p19 p30 rfl
        ·
         obtain rfl : n = 5000 := Nat.le_antisymm (Nat.lt_succ_iff.mp r0) l7
         exact mk_wit p2 p10 p17 p31 rfl

theorem OMA.solution : OMA.R_oeis_a389517_R1.H1 := by
  intro n hn1 hn2
  have l0 : 3287 ≤ n := hn1
  have r0 : n < 5001 := Nat.lt_succ_of_le hn2
  rcases Nat.lt_or_ge n 4151 with r1 | l1
  ·
   rcases Nat.lt_or_ge n 3671 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 3479 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3383 with r4 | l4
     ·
      exact range_0 n l0 r4
     ·
      exact range_1 n l4 r3
    ·
     rcases Nat.lt_or_ge n 3575 with r4 | l4
     ·
      exact range_2 n l3 r4
     ·
      exact range_3 n l4 r2
   ·
    rcases Nat.lt_or_ge n 3863 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 3767 with r4 | l4
     ·
      exact range_4 n l2 r4
     ·
      exact range_5 n l4 r3
    ·
     rcases Nat.lt_or_ge n 3959 with r4 | l4
     ·
      exact range_6 n l3 r4
     ·
      rcases Nat.lt_or_ge n 4055 with r5 | l5
      ·
       exact range_7 n l4 r5
      ·
       exact range_8 n l5 r1
  ·
   rcases Nat.lt_or_ge n 4535 with r2 | l2
   ·
    rcases Nat.lt_or_ge n 4343 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4247 with r4 | l4
     ·
      exact range_9 n l1 r4
     ·
      exact range_10 n l4 r3
    ·
     rcases Nat.lt_or_ge n 4439 with r4 | l4
     ·
      exact range_11 n l3 r4
     ·
      exact range_12 n l4 r2
   ·
    rcases Nat.lt_or_ge n 4727 with r3 | l3
    ·
     rcases Nat.lt_or_ge n 4631 with r4 | l4
     ·
      exact range_13 n l2 r4
     ·
      exact range_14 n l4 r3
    ·
     rcases Nat.lt_or_ge n 4823 with r4 | l4
     ·
      exact range_15 n l3 r4
     ·
      rcases Nat.lt_or_ge n 4919 with r5 | l5
      ·
       exact range_16 n l4 r5
      ·
       exact range_17 n l5 r0
