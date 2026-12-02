import OMAReductions.R_oeis_a087319_R1

open OMA.S_oeis_a087319

private theorem card_divisors_two_mul_odd {m : ℕ} (hm : m % 2 = 1) :
    (Nat.divisors (2 * m)).card = 2 * (Nat.divisors m).card := by
  have hdisj : Disjoint m.divisors (m.divisors.image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rcases Finset.mem_image.mp hd2 with ⟨e, _, rfl⟩
    have hdvd : 2 * e ∣ m := Nat.dvd_of_mem_divisors hd1
    have h2 : 2 ∣ m := dvd_trans ⟨e, rfl⟩ hdvd
    omega
  have hunion : (2 * m).divisors = m.divisors ∪ m.divisors.image (2 * ·) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or]
    constructor
    · rintro ⟨hd, hm'⟩
      by_cases h2 : 2 ∣ d
      · right
        rcases h2 with ⟨e, rfl⟩
        refine ⟨e, ⟨?_, hm'⟩, rfl⟩
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
      · left
        refine ⟨?_, hm'⟩
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.dvd_of_dvd_mul_left hd
    · rintro (⟨hd, hm'⟩ | ⟨e, ⟨he, hm'⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hd 2, hm'⟩
      · exact ⟨Nat.mul_dvd_mul_left 2 he, hm'⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => by omega)]
  ring

private theorem card_divisors_three_imp_sq {m : ℕ} (hm0 : m ≠ 0) (hcard : m.divisors.card = 3) :
    ∃ x : ℕ, m = x * x := by
  let S := m.divisors
  let S1 := S.filter (fun d => d * d < m)
  let S2 := S.filter (fun d => m < d * d)
  let S0 := S.filter (fun d => d * d = m)
  have hpart : S.card = S1.card + S2.card + S0.card := by
    have h12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have h120 : Disjoint (S1 ∪ S2) S0 := by
      rw [Finset.disjoint_left]
      intro d hd h0
      simp only [Finset.mem_union, Finset.mem_filter, S1, S2, S0] at hd h0
      rcases hd with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
    have hu : S = (S1 ∪ S2) ∪ S0 := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter, S1, S2, S0]
      constructor
      · intro hd
        rcases lt_trichotomy (d * d) m with h | h | h
        · exact Or.inl (Or.inl ⟨hd, h⟩)
        · exact Or.inr ⟨hd, h⟩
        · exact Or.inl (Or.inr ⟨hd, h⟩)
      · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd
    rw [hu, Finset.card_union_of_disjoint h120, Finset.card_union_of_disjoint h12]
  have hdiv_inv : ∀ d : ℕ, d ∣ m → m / (m / d) = d := by
    intro d hd
    have hq : m / d * d = m := Nat.div_mul_cancel hd
    have hq0 : 0 < m / d := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at hq; exact hm0 hq.symm)
    calc
      m / (m / d) = (m / d * d) / (m / d) := by rw [hq]
      _ = d := Nat.mul_div_cancel_left d hq0
  have hbij : S1.card = S2.card := by
    refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
    · intro d hd
      dsimp only [S2, S1, S] at hd ⊢
      rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, hm0'⟩, hsq⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm0)
      have hq : m / d * d = m := Nat.div_mul_cancel hdvd
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hm0'⟩, ?_⟩
      nlinarith
    · intro a ha b hb hab
      dsimp only [S1, S] at ha hb
      rw [Finset.mem_filter, Nat.mem_divisors] at ha hb
      rw [← hdiv_inv a ha.1.1, ← hdiv_inv b hb.1.1, hab]
    · intro e he
      dsimp only [S2, S1, S] at he ⊢
      rw [Finset.mem_filter, Nat.mem_divisors] at he
      rcases he with ⟨⟨he_dvd, hm0'⟩, hsq⟩
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (Nat.pos_of_ne_zero hm0)
      have hq : m / e * e = m := Nat.div_mul_cancel he_dvd
      have hq0 : 0 < m / e := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at hq; exact hm0 hq.symm)
      refine ⟨m / e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he_dvd, hm0'⟩, ?_⟩, hdiv_inv e he_dvd⟩
      have hlt : m / e < e := Nat.lt_of_not_le (fun hle => by nlinarith)
      calc
        m / e * (m / e) < m / e * e := Nat.mul_lt_mul_of_pos_left hlt hq0
        _ = m := hq
  have hScard : S.card = 3 := hcard
  have h0_pos : 0 < S0.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h0_pos
  simp only [Finset.mem_filter, S0] at hx
  exact ⟨x, hx.2.symm⟩

private theorem case_27 (k : ℕ) : tau (27 ^ k + 1) ≠ tau 27 := by
  have htau27 : tau 27 = 4 := by decide
  rw [htau27]
  cases k with
  | zero => decide
  | succ k =>
    let a : ℕ := 3 ^ (k + 1)
    let b : ℕ := a ^ 2 - a + 1
    let M : ℕ := 27 ^ (k + 1) + 1
    have ha3 : 3 ≤ a := by
      simpa [a] using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ k + 1)
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have hpow27 : 27 ^ (k + 1) = a ^ 3 := by
      dsimp [a]
      rw [show (27 : ℕ) = 3 ^ 3 by decide, ← pow_mul, mul_comm, pow_mul]
    have hfac : M = (a + 1) * b := by
      dsimp [M, b]
      rw [hpow27]
      zify [ha2]
      ring
    have ha_odd : a % 2 = 1 := by
      dsimp [a]
      rw [Nat.pow_mod]
      norm_num
    have h2dvd : 2 ∣ a + 1 := by omega
    have h2M : 2 ∣ M := dvd_trans h2dvd ⟨b, hfac⟩
    have haM : a + 1 ∣ M := ⟨b, hfac⟩
    have hbM : b ∣ M := ⟨a + 1, by rw [mul_comm]; exact hfac⟩
    have h12 : 1 < 2 := by omega
    have h2a : 2 < a + 1 := by omega
    have hab : a + 1 < b := by
      dsimp [b]
      zify [ha2]
      nlinarith
    have hbM_lt : b < M := by
      dsimp [M, b]
      rw [hpow27]
      zify [ha2]
      nlinarith
    have hM0 : M ≠ 0 := by dsimp [M]; omega
    have hsub : ({1, 2, a + 1, b, M} : Finset ℕ) ⊆ M.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, hM0⟩
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact one_dvd M
      · exact h2M
      · exact haM
      · exact hbM
      · exact dvd_rfl
    have hcard5 : ({1, 2, a + 1, b, M} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
      · simp; omega
      · simp; omega
    have hle : 5 ≤ tau M := by
      dsimp [tau]
      rw [← hcard5]
      exact Finset.card_le_card hsub
    change tau M ≠ 4
    omega

private theorem case_45 (k : ℕ) : tau (45 ^ k + 1) ≠ tau 45 := by
  have htau45 : tau 45 = 6 := by decide
  rw [htau45]
  cases k with
  | zero => decide
  | succ k =>
    intro htau
    let M : ℕ := 45 ^ (k + 1) + 1
    have hmod4 : M % 4 = 2 := by
      dsimp [M]
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    let m : ℕ := M / 2
    have hM_eq : M = 2 * m := by dsimp [m]; omega
    have hm_odd : m % 2 = 1 := by dsimp [m]; omega
    have hm0 : m ≠ 0 := by omega
    have h2 : tau M = 2 * tau m := by
      dsimp [tau]
      rw [hM_eq]
      exact card_divisors_two_mul_odd hm_odd
    change tau M = 6 at htau
    have htm3 : m.divisors.card = 3 := by
      change tau m = 3
      omega
    obtain ⟨x, hx⟩ := card_divisors_three_imp_sq hm0 htm3
    have hmod3 : M % 3 = 1 := by
      dsimp [M]
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    have hsq_mod3 : (2 * (x * x)) % 3 = 1 := by
      rw [← hx, ← hM_eq]
      exact hmod3
    have hx_mod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rw [Nat.mul_mod, Nat.mul_mod x x] at hsq_mod3
    rcases hx_mod with h | h | h <;> simp [h] at hsq_mod3

theorem OMA.solution : OMA.R_oeis_a087319_R1.H1 := by
  intro n hn k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact case_27 k
  · exact case_45 k
