import OMAReductions.R_oeis_a121111_R1

open OMA.S_oeis_a121111

private def dp3 (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n < 10 then n
  else if n < 100 then (n % 10) * (n / 10)
  else (n % 10) * ((n / 10) % 10) * (n / 100)

private lemma dp_eq_dp3 {n : ℕ} (hn : n ≤ 300) : dp n = dp3 n := by
  dsimp [dp, dp3]
  by_cases h0 : n = 0
  · subst h0
    simp
  · by_cases h10 : n < 10
    · simp only [h0, ↓reduceIte, h10]
      rw [Nat.digits_of_lt 10 n h0 h10]
      simp
    · have h10' : 0 < n := Nat.pos_of_ne_zero h0
      rw [Nat.digits_def' (by decide) h10']
      have hdiv_pos : 0 < n / 10 := by omega
      by_cases h100 : n < 100
      · simp only [h0, ↓reduceIte, h10, h100]
        rw [Nat.digits_of_lt 10 (n / 10) (by omega) (by omega)]
        simp [mul_comm]
      · simp only [h0, ↓reduceIte, h10, h100]
        rw [Nat.digits_def' (by decide) hdiv_pos]
        rw [Nat.digits_of_lt 10 (n / 10 / 10) (by omega) (by omega)]
        have hdiv100 : n / 10 / 10 = n / 100 := by omega
        rw [hdiv100]
        simp [mul_comm, mul_assoc]

private lemma dp3_le {n : ℕ} (hn : n ≤ 300) : dp3 n ≤ 300 := by
  dsimp [dp3]
  split_ifs with h0 h10 h100
  · omega
  · omega
  · exact le_trans (Nat.mul_le_mul (by omega : n % 10 ≤ 9) (by omega : n / 10 ≤ 9)) (by decide)
  · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega : n % 10 ≤ 9) (by omega : (n / 10) % 10 ≤ 9)) (by omega : n / 100 ≤ 3)) (by decide)

private lemma dp_iter_eq_dp3_iter : ∀ k n : ℕ, n ≤ 300 → dp^[k] n = dp3^[k] n
  | 0, _, _ => rfl
  | k + 1, n, hn => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dp_eq_dp3 hn]
    exact dp_iter_eq_dp3_iter k (dp3 n) (dp3_le hn)

private theorem all_dp3_lt10 : (List.range 301).all (fun n => dp3^[11] n < 10) = true := by
  set_option maxRecDepth 4096 in
  decide

theorem OMA.solution : OMA.R_oeis_a121111_R1.H1 := by
  intro n hn _ _
  rw [dp_iter_eq_dp3_iter 11 n hn]
  have hm : n ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hok := (List.all_eq_true.mp all_dp3_lt10) n hm
  simpa using hok
