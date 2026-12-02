import OMAReductions.R_oeis_a282290_R1

-- Step oeis-a282290.R1.H1: hypothesis H1 of reduction oeis-a282290.R1
-- Credit: @green-notes

open OMA.S_oeis_a282290

private lemma isProperPrimePow_of_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    IsProperPrimePow (p ^ k) := by
  refine ⟨hp.isPrimePow.pow (by omega), ?_⟩
  intro hprime
  have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  have heq : p = p ^ k := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : p < p ^ 2 := by nlinarith
  have hle : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

private lemma pp_4 : IsProperPrimePow 4 := by
  simpa using isProperPrimePow_of_pow (p := 2) (k := 2) Nat.prime_two (by omega)

private lemma pp_8 : IsProperPrimePow 8 := by
  simpa using isProperPrimePow_of_pow (p := 2) (k := 3) Nat.prime_two (by omega)

private lemma pp_9 : IsProperPrimePow 9 := by
  simpa using isProperPrimePow_of_pow (p := 3) (k := 2) Nat.prime_three (by omega)

private lemma pp_16 : IsProperPrimePow 16 := by
  simpa using isProperPrimePow_of_pow (p := 2) (k := 4) Nat.prime_two (by omega)

private lemma pp_25 : IsProperPrimePow 25 := by
  simpa using isProperPrimePow_of_pow (p := 5) (k := 2) Nat.prime_five (by omega)

private def noSmallSqDvd (v : ℕ) : Bool :=
  (List.range 13).all fun i => !decide ((i + 2) * (i + 2) ∣ v)

private lemma sqfree_of_noSmallSqDvd {v : ℕ} (hv1 : 1 < v) (hv2 : v < 225)
    (h : noSmallSqDvd v = true) : Squarefree v := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hple : p * p ≤ v := Nat.le_of_dvd (by omega) hdvd
  have hp15 : p < 15 := by nlinarith
  have hmem : p - 2 ∈ List.range 13 := by
    rw [List.mem_range]
    omega
  simp only [noSmallSqDvd, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have hndvd := h (p - 2) hmem
  have hpeq : p - 2 + 2 = p := by omega
  rw [hpeq] at hndvd
  exact hndvd hdvd

private def hasSmallWitness (n : ℕ) : Bool :=
  [4, 8, 9, 16, 25].any fun u => decide (u + 2 ≤ n) && noSmallSqDvd (n - u)

private lemma hasSmallWitness_all :
    (List.range 192).all (fun i => hasSmallWitness (i + 9)) = true := by
  decide

private lemma mem_pp {u : ℕ} (hu : u ∈ [4, 8, 9, 16, 25]) : IsProperPrimePow u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact pp_4
  · exact pp_8
  · exact pp_9
  · exact pp_16
  · exact pp_25

theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := by
  intro n hle hgt
  have hmem : n - 9 ∈ List.range 192 := by
    rw [List.mem_range]
    omega
  have hall := hasSmallWitness_all
  rw [List.all_eq_true] at hall
  have hw := hall (n - 9) hmem
  have hneq : n - 9 + 9 = n := by omega
  rw [hneq] at hw
  simp only [hasSmallWitness, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨u, hu_mem, hu_le, hsq⟩ := hw
  unfold a
  rw [Finset.card_pos]
  refine ⟨u, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, mem_pp hu_mem, by omega, ?_⟩
  exact sqfree_of_noSmallSqDvd (by omega) (by omega) hsq
