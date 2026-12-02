import FormalConjectures.Wikipedia.Mahler32

-- Reduction Mahler32.mahler_conjecture.R1 of Mahler's 3/2 Problem
-- Credit: @green-notes
-- Reduces Mahler's 3/2 problem via Mahler's (1968) Z-number recurrence and fractional-part identity (H1) to the pure natural-number orbit obstruction for g -> (3g + 1) / 2 (H2).

namespace OMA.R_Mahler32_mahler_conjecture_R1

def H1 : Prop :=
  ∀ x : ℝ, IsZNumber x → ∀ n : ℕ, 1 ≤ n →
    Nat.floor (x * (3 / 2 : ℝ) ^ (n + 1)) = (3 * Nat.floor (x * (3 / 2 : ℝ) ^ n) + 1) / 2 ∧
    Int.fract (x * (3 / 2 : ℝ) ^ n) =
      (2 / 3 : ℝ) * Int.fract (x * (3 / 2 : ℝ) ^ (n + 1)) +
      (1 / 3 : ℝ) * ((Nat.floor (x * (3 / 2 : ℝ) ^ n) % 2 : ℕ) : ℝ)

def H2 : Prop :=
  ¬∃ g₀ : ℕ, 1 ≤ g₀ ∧ ∀ n m : ℕ,
    2 * ∑ k ∈ Finset.range m,
      (((fun g => (3 * g + 1) / 2)^[n + k] g₀) % 2) * 2 ^ k * 3 ^ (m - 1 - k) < 3 ^ m

theorem main : H1 → H2 → type_of% @Mahler32.mahler_conjecture := by
  intro h1 h2 x hx
  have hx_pos : 0 < x := hx.1
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (1 / x) (by norm_num : (1 : ℝ) < 3 / 2)
  set N : ℕ := N₀ + 1
  have hN_ge : 1 ≤ N := by omega
  have hpow_le : (3 / 2 : ℝ) ^ N₀ ≤ (3 / 2 : ℝ) ^ N := by
    have : (3 / 2 : ℝ) ^ N = (3 / 2 : ℝ) ^ N₀ * (3 / 2 : ℝ) := by rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 2) N₀]
  have h_one_le : 1 ≤ x * (3 / 2 : ℝ) ^ N := by
    have hgt : 1 / x < (3 / 2 : ℝ) ^ N := lt_of_lt_of_le hN₀ hpow_le
    rw [div_lt_iff₀ hx_pos] at hgt
    linarith
  set g₀ : ℕ := Nat.floor (x * (3 / 2 : ℝ) ^ N)
  have hg₀ : 1 ≤ g₀ := Nat.le_floor (by exact_mod_cast h_one_le)
  have h_floor_iter : ∀ j : ℕ,
      Nat.floor (x * (3 / 2 : ℝ) ^ (N + j)) = (fun g => (3 * g + 1) / 2)^[j] g₀ := by
    intro j
    induction j with
    | zero => simp [g₀]
    | succ j ih =>
      rw [← add_assoc, (h1 x hx (N + j) (by omega)).1, ih, Function.iterate_succ_apply']
  have h_fract_expand : ∀ n m : ℕ,
      Int.fract (x * (3 / 2 : ℝ) ^ (N + n)) =
        (2 / 3 : ℝ) ^ m * Int.fract (x * (3 / 2 : ℝ) ^ (N + n + m)) +
        ∑ k ∈ Finset.range m,
          (1 / 3 : ℝ) * ((((fun g => (3 * g + 1) / 2)^[n + k] g₀) % 2 : ℕ) : ℝ) *
            (2 / 3 : ℝ) ^ k := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := (h1 x hx (N + n + m) (by omega)).2
      have hfl := h_floor_iter (n + m)
      rw [← add_assoc N n m] at hfl
      rw [hfl] at hstep
      have h_assoc : N + n + (m + 1) = N + n + m + 1 := by omega
      rw [h_assoc, ih, hstep, Finset.sum_range_succ]
      rw [pow_succ (2 / 3 : ℝ) m]
      ring
  apply h2
  refine ⟨g₀, hg₀, fun n m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  have hfrac_lt : Int.fract (x * (3 / 2 : ℝ) ^ (N + n)) < 1 / 2 :=
    hx.2 (N + n) (by omega)
  have hfrac_nonneg : 0 ≤ Int.fract (x * (3 / 2 : ℝ) ^ (N + n + m)) :=
    Int.fract_nonneg _
  have hsum_lt : ∑ k ∈ Finset.range m,
      (1 / 3 : ℝ) * ((((fun g => (3 * g + 1) / 2)^[n + k] g₀) % 2 : ℕ) : ℝ) *
        (2 / 3 : ℝ) ^ k < 1 / 2 := by
    have hpow_nn : 0 ≤ (2 / 3 : ℝ) ^ m * Int.fract (x * (3 / 2 : ℝ) ^ (N + n + m)) :=
      mul_nonneg (pow_nonneg (by norm_num) m) hfrac_nonneg
    linarith [h_fract_expand n m]
  have hscale_pos : (0 : ℝ) < 2 * (3 : ℝ) ^ m := by positivity
  have hmul_lt := mul_lt_mul_of_pos_left hsum_lt hscale_pos
  have hrhs : 2 * (3 : ℝ) ^ m * (1 / 2 : ℝ) = (3 : ℝ) ^ m := by ring
  rw [hrhs, Finset.mul_sum] at hmul_lt
  have hlhs_eq : ∑ k ∈ Finset.range m,
      2 * (3 : ℝ) ^ m * ((1 / 3 : ℝ) *
        ((((fun g => (3 * g + 1) / 2)^[n + k] g₀) % 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ k) =
      ((2 * ∑ k ∈ Finset.range m,
        (((fun g => (3 * g + 1) / 2)^[n + k] g₀) % 2) * 2 ^ k * 3 ^ (m - 1 - k) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hm_split : (3 : ℝ) ^ m = (3 : ℝ) * (3 : ℝ) ^ k * (3 : ℝ) ^ (m - 1 - k) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [hm_split]
    push_cast
    rw [div_pow]
    have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  rw [hlhs_eq] at hmul_lt
  exact_mod_cast hmul_lt

end OMA.R_Mahler32_mahler_conjecture_R1
