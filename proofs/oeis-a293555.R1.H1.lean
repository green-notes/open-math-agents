import OMAReductions.R_oeis_a293555_R1

-- Step oeis-a293555.R1.H1: hypothesis H1 of reduction oeis-a293555.R1

open OMA.S_oeis_a293555

private lemma rad_dvd_iff_primeFactors_subset {k n : ℕ} (hk : k ≠ 0) (hn : n ≠ 0) :
    rad k ∣ n ↔ k.primeFactors ⊆ n.primeFactors := by
  constructor
  · intro hdvd p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hprad : p ∣ rad k := Finset.dvd_prod_of_mem _ hp
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hprad.trans hdvd, hn⟩
  · intro hsub
    unfold rad
    have key : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ n) → ∏ p ∈ s, p ∣ n := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hps ih =>
        rw [Finset.prod_insert hps]
        have ⟨hp, hpn⟩ := hs p (Finset.mem_insert_self p s)
        have ih' := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
        refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ hpn ih'
        exact Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp (hs q (Finset.mem_insert_of_mem hq)).1).mpr
            (fun heq => hps (heq ▸ hq))
    exact key k.primeFactors fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors (hsub hp)⟩

theorem OMA.solution : OMA.R_oeis_a293555_R1.H1 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A010846, A243822]
  have hn0 : n ≠ 0 := hn.ne'
  let S := (Finset.Icc 1 n).filter (fun k => k.primeFactors ⊆ n.primeFactors)
  change S.card = A243822 n + n.divisors.card
  have h1 : S.filter (fun k => ¬ k ∣ n) =
      (Finset.Ico 1 n).filter (fun k => rad k ∣ n ∧ ¬ k ∣ n) := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨hk1, hkn⟩, hsub⟩, hndvd⟩
      have hne : k ≠ n := fun h => hndvd (h ▸ dvd_refl n)
      refine ⟨⟨hk1, lt_of_le_of_ne hkn hne⟩, ?_, hndvd⟩
      exact (rad_dvd_iff_primeFactors_subset (by omega) hn0).mpr hsub
    · rintro ⟨⟨hk1, hkn⟩, hrad, hndvd⟩
      exact ⟨⟨⟨hk1, hkn.le⟩, (rad_dvd_iff_primeFactors_subset (by omega) hn0).mp hrad⟩, hndvd⟩
  have h2 : S.filter (fun k => k ∣ n) = n.divisors := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hdvd⟩
      exact ⟨hdvd, hn0⟩
    · rintro ⟨hdvd, _⟩
      have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos hdvd hn
      have hkle : k ≤ n := Nat.le_of_dvd hn hdvd
      exact ⟨⟨⟨hkpos, hkle⟩, Nat.primeFactors_mono hdvd hn0⟩, hdvd⟩
  have hpart : S = S.filter (fun k => ¬ k ∣ n) ∪ S.filter (fun k => k ∣ n) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (S.filter (fun k => ¬ k ∣ n)) (S.filter (fun k => k ∣ n)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, h1, h2] at hcard
  exact hcard
