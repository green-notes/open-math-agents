import FormalConjectures.GreensOpenProblems.«87»

-- Reduction Green87.green_87.asymptotic.R1 of Green's Open Problem 87 (asymptotic)
-- Credit: @green-notes
-- Reduces Green's Problem 87 asymptotic to the Green-Sawhney (2026) continuous 1-periodic profile theorem (H1) and asymptotic invariance under k -> 3k (H2), which forces the profile to be constant by irrationality of log_2 3.

namespace OMA.R_Green87_green_87_asymptotic_R1

open Filter Asymptotics Topology

private lemma irrational_log3_div_log2 : Irrational (Real.log 3 / Real.log 2) := by
  rintro ⟨q, hq⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    rw [hq]
    exact div_pos hlog3 hlog2
  have hq_rat_pos : 0 < q := by exact_mod_cast hq_pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_rat_pos
  have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den q).symm
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.den : ℝ) * Real.log 3 = (q.num : ℝ) * Real.log 2 := by
    have h1 : Real.log 3 / Real.log 2 = (q.num : ℝ) / (q.den : ℝ) := hq.symm.trans hq_eq
    rw [div_eq_div_iff (ne_of_gt hlog2) hden_ne] at h1
    linarith
  have hexp : Real.exp ((q.den : ℝ) * Real.log 3) = Real.exp ((q.num : ℝ) * Real.log 2) :=
    congrArg Real.exp hmul
  set m : ℕ := q.num.toNat
  have hm_eq : (m : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hm_pos : 0 < m := by omega
  have hpow : (3 : ℝ) ^ q.den = (2 : ℝ) ^ m := by
    have hqnum_cast : (q.num : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq.symm
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3), hqnum_cast,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    exact hexp
  have hnat : (3 : ℕ) ^ q.den = 2 ^ m := by exact_mod_cast hpow
  have hdvd : 2 ∣ 3 ^ q.den := by
    rw [hnat]
    exact dvd_pow_self 2 (Nat.ne_of_gt hm_pos)
  have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  norm_num at h23

private lemma periodic_nsmul {f : ℝ → ℝ} {α : ℝ} (hf : ∀ t, f (t + α) = f t) (t : ℝ) (k : ℕ) :
    f (t + (k : ℝ) * α) = f t := by
  induction k with
  | zero => simp
  | succ n ih =>
    have heq : t + ((n + 1 : ℕ) : ℝ) * α = (t + (n : ℝ) * α) + α := by push_cast; ring
    rw [heq, hf, ih]

private lemma periodic_zsmul {f : ℝ → ℝ} {α : ℝ} (hf : ∀ t, f (t + α) = f t) (t : ℝ) (m : ℤ) :
    f (t + (m : ℝ) * α) = f t := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact periodic_nsmul hf t k
  · have h := periodic_nsmul hf (t + ((-(k : ℤ) : ℤ) : ℝ) * α) k
    have heq : t + ((-(k : ℤ) : ℤ) : ℝ) * α + (k : ℝ) * α = t := by push_cast; ring
    rw [heq] at h
    exact h.symm

private lemma const_of_two_periods {f : ℝ → ℝ} {α : ℝ} (hcont : Continuous f)
    (h1 : ∀ t, f (t + 1) = f t) (hα : ∀ t, f (t + α) = f t) (hirr : Irrational α) :
    ∀ x : ℝ, f x = f 0 := by
  have hper_comb : ∀ t : ℝ, ∀ z m : ℤ, f (t + ((z : ℝ) * α - (m : ℝ))) = f t := by
    intro t z m
    have hstep := periodic_zsmul h1 (t + (z : ℝ) * α) (-m)
    have heq : t + (z : ℝ) * α + ((-m : ℤ) : ℝ) * 1 = t + ((z : ℝ) * α - (m : ℝ)) := by
      push_cast; ring
    rw [heq] at hstep
    rw [hstep, periodic_zsmul hα]
  have hsmall : ∀ N : ℕ, 0 < N → ∃ d : ℝ, 0 < d ∧ d < 1 / (N : ℝ) ∧ ∀ t, f (t + d) = f t := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let g : Fin (N + 1) → Fin N := fun k =>
      ⟨Nat.floor ((N : ℝ) * Int.fract ((k : ℝ) * α)),
        (Nat.floor_lt (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _))).mpr
          ((mul_lt_iff_lt_one_right hN_pos).mpr (Int.fract_lt_one _))⟩
    obtain ⟨j, k, hjk, hgk⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    have hfl_eq : Nat.floor ((N : ℝ) * Int.fract ((j : ℝ) * α)) =
        Nat.floor ((N : ℝ) * Int.fract ((k : ℝ) * α)) :=
      congrArg Fin.val hgk
    set m₀ : ℕ := Nat.floor ((N : ℝ) * Int.fract ((j : ℝ) * α))
    have hj_lo : (m₀ : ℝ) ≤ (N : ℝ) * Int.fract ((j : ℝ) * α) :=
      Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _))
    have hj_hi : (N : ℝ) * Int.fract ((j : ℝ) * α) < (m₀ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hk_lo : (m₀ : ℝ) ≤ (N : ℝ) * Int.fract ((k : ℝ) * α) := by
      rw [hfl_eq]
      exact Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _))
    have hk_hi : (N : ℝ) * Int.fract ((k : ℝ) * α) < (m₀ : ℝ) + 1 := by
      rw [hfl_eq]
      exact Nat.lt_floor_add_one _
    have hne_fract : Int.fract ((j : ℝ) * α) ≠ Int.fract ((k : ℝ) * α) := by
      intro heq
      have hjk_val : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
      have hjk_z : ((j : ℤ) - (k : ℤ)) ≠ 0 := by omega
      have hsub : ((j : ℝ) - (k : ℝ)) * α =
          ((⌊(j : ℝ) * α⌋ - ⌊(k : ℝ) * α⌋ : ℤ) : ℝ) := by
        have h1j := Int.floor_add_fract ((j : ℝ) * α)
        have h1k := Int.floor_add_fract ((k : ℝ) * α)
        push_cast
        linarith
      have hrat : α = (((⌊(j : ℝ) * α⌋ - ⌊(k : ℝ) * α⌋ : ℤ) / ((j : ℤ) - (k : ℤ)) : ℚ) : ℝ) := by
        push_cast
        rw [eq_div_iff (by exact_mod_cast hjk_z)]
        push_cast at hsub
        linarith
      exact hirr ⟨_, hrat.symm⟩
    rcases lt_or_gt_of_ne hne_fract with hlt | hgt
    · refine ⟨Int.fract ((k : ℝ) * α) - Int.fract ((j : ℝ) * α), sub_pos.mpr hlt, ?_, ?_⟩
      · rw [lt_div_iff₀' hN_pos]
        linarith
      · intro t
        have hd : Int.fract ((k : ℝ) * α) - Int.fract ((j : ℝ) * α) =
            (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * α -
            ((⌊(k : ℝ) * α⌋ - ⌊(j : ℝ) * α⌋ : ℤ) : ℝ) := by
          have h1j := Int.floor_add_fract ((j : ℝ) * α)
          have h1k := Int.floor_add_fract ((k : ℝ) * α)
          push_cast
          linarith
        rw [hd]
        exact hper_comb t ((k : ℤ) - (j : ℤ)) (⌊(k : ℝ) * α⌋ - ⌊(j : ℝ) * α⌋)
    · refine ⟨Int.fract ((j : ℝ) * α) - Int.fract ((k : ℝ) * α), sub_pos.mpr hgt, ?_, ?_⟩
      · rw [lt_div_iff₀' hN_pos]
        linarith
      · intro t
        have hd : Int.fract ((j : ℝ) * α) - Int.fract ((k : ℝ) * α) =
            (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * α -
            ((⌊(j : ℝ) * α⌋ - ⌊(k : ℝ) * α⌋ : ℤ) : ℝ) := by
          have h1j := Int.floor_add_fract ((j : ℝ) * α)
          have h1k := Int.floor_add_fract ((k : ℝ) * α)
          push_cast
          linarith
        rw [hd]
        exact hper_comb t ((j : ℤ) - (k : ℤ)) (⌊(j : ℝ) * α⌋ - ⌊(k : ℝ) * α⌋)
  intro x
  by_contra hne
  have hε : 0 < dist (f x) (f 0) := dist_pos.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) _ hε
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hδ_pos
  obtain ⟨d, hd_pos, hd_lt, hfd⟩ := hsmall (N + 1) (Nat.succ_pos N)
  have hd_δ : d < δ := lt_trans hd_lt (by push_cast; exact hN_lt)
  set r : ℤ := Int.floor (x / d)
  set y : ℝ := x - (r : ℝ) * d
  have hy0 : 0 ≤ y := by
    have hfl := Int.floor_le (x / d)
    have := (le_div_iff₀ hd_pos).mp hfl
    linarith
  have hyd : y < d := by
    have hfl := Int.lt_floor_add_one (x / d)
    have := (div_lt_iff₀ hd_pos).mp hfl
    linarith
  have hdist : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0]
    exact lt_trans hyd hd_δ
  have hfx_eq : f x = f y := by
    have hper_r := periodic_zsmul hfd y r
    have hxy : y + (r : ℝ) * d = x := by simp [y]
    rw [hxy] at hper_r
    exact hper_r
  have hlt := hδ hdist
  rw [← hfx_eq] at hlt
  exact lt_irrefl _ hlt

def H1 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) →
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, 0 < f t) ∧ (∀ t, f (t + 1) = f t) ∧
      Tendsto
        (fun k : ℕ ↦ p k / ((k : ℝ) ^ (-Green87.δ) * (Real.log k) ^ (-(3 / 2 : ℝ))) -
          f (Real.log k / Real.log 2))
        atTop (𝓝 0)

def H2 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) →
    Tendsto
      (fun k : ℕ ↦
        p (3 * k) / (((3 * k : ℕ) : ℝ) ^ (-Green87.δ) * (Real.log ((3 * k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ))) -
        p k / ((k : ℝ) ^ (-Green87.δ) * (Real.log k) ^ (-(3 / 2 : ℝ))))
      atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @Green87.green_87.asymptotic := by
  intro h1 h2 p hp
  obtain ⟨f, hf_cont, hf_pos, hf_per1, hq_sub⟩ := h1 p hp
  have hdiff := h2 p hp
  set α : ℝ := Real.log 3 / Real.log 2
  let q : ℕ → ℝ := fun k => p k / ((k : ℝ) ^ (-Green87.δ) * (Real.log k) ^ (-(3 / 2 : ℝ)))
  have h3k_top : Tendsto (fun k : ℕ => 3 * k) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun a ha => by omega⟩
  have hq3_sub : Tendsto (fun k : ℕ => q (3 * k) - f (Real.log ((3 * k : ℕ) : ℝ) / Real.log 2))
      atTop (𝓝 0) :=
    hq_sub.comp h3k_top
  have hlog3k : ∀ᶠ k : ℕ in atTop,
      Real.log ((3 * k : ℕ) : ℝ) / Real.log 2 = Real.log (k : ℝ) / Real.log 2 + α := by
    rw [eventually_atTop]
    refine ⟨1, fun k hk => ?_⟩
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; rfl
    rw [hcast, Real.log_mul (by norm_num) hk_ne]
    simp only [α]
    ring
  have hf_diff : Tendsto (fun k : ℕ => f (Real.log (k : ℝ) / Real.log 2 + α) -
      f (Real.log (k : ℝ) / Real.log 2)) atTop (𝓝 0) := by
    have hcomb : Tendsto (fun k : ℕ =>
        (q (3 * k) - q k) - (q (3 * k) - f (Real.log ((3 * k : ℕ) : ℝ) / Real.log 2)) +
        (q k - f (Real.log (k : ℝ) / Real.log 2))) atTop (𝓝 (0 - 0 + 0)) :=
      (hdiff.sub hq3_sub).add hq_sub
    rw [sub_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hlog3k] with k hk
    rw [hk]
    ring
  have hf_perA : ∀ t : ℝ, f (t + α) = f t := by
    intro t
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let E : ℕ → ℝ := fun M => Real.exp (((M : ℝ) + t) * Real.log 2)
    let kSeq : ℕ → ℕ := fun M => Nat.ceil (E M)
    have hE_top : Tendsto E atTop atTop := by
      refine Real.tendsto_exp_atTop.comp ?_
      exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hlog2_pos)
    have hk_top : Tendsto kSeq atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨M₀, hM₀⟩ := tendsto_atTop_atTop.mp hE_top (b : ℝ)
      refine ⟨M₀, fun M hM => ?_⟩
      exact_mod_cast le_trans (hM₀ M hM) (Nat.le_ceil (E M))
    have hratio : Tendsto (fun M : ℕ => (kSeq M : ℝ) / E M) atTop (𝓝 1) := by
      have hE_ev : ∀ᶠ M : ℕ in atTop, 1 ≤ E M := (tendsto_atTop.mp hE_top) 1
      have hinv : Tendsto (fun M : ℕ => 1 + (E M)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hE_top)
      rw [add_zero] at hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
      · filter_upwards [hE_ev] with M hM
        have hEpos : 0 < E M := lt_of_lt_of_le one_pos hM
        exact (one_le_div hEpos).mpr (Nat.le_ceil (E M))
      · filter_upwards [hE_ev] with M hM
        have hEpos : 0 < E M := lt_of_lt_of_le one_pos hM
        have hceil : (kSeq M : ℝ) < E M + 1 := Nat.ceil_lt_add_one (le_of_lt hEpos)
        rw [div_le_iff₀ hEpos, add_mul, one_mul, inv_mul_cancel₀ (ne_of_gt hEpos)]
        exact le_of_lt hceil
    have hlog_ratio : Tendsto (fun M : ℕ => Real.log ((kSeq M : ℝ) / E M) / Real.log 2)
        atTop (𝓝 (Real.log 1 / Real.log 2)) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).div_const _
    rw [Real.log_one, zero_div] at hlog_ratio
    have harg : Tendsto (fun M : ℕ => Real.log (kSeq M : ℝ) / Real.log 2 - (M : ℝ))
        atTop (𝓝 t) := by
      have hsum : Tendsto (fun M : ℕ => t + Real.log ((kSeq M : ℝ) / E M) / Real.log 2)
          atTop (𝓝 (t + 0)) := tendsto_const_nhds.add hlog_ratio
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [(tendsto_atTop.mp hE_top) 1] with M hM
      have hEpos : 0 < E M := lt_of_lt_of_le one_pos hM
      have hkpos : 0 < (kSeq M : ℝ) := lt_of_lt_of_le hEpos (Nat.le_ceil _)
      rw [Real.log_div (ne_of_gt hkpos) (ne_of_gt hEpos)]
      simp only [E, Real.log_exp]
      field_simp [ne_of_gt hlog2_pos]
      ring
    have hcomp_zero : Tendsto (fun M : ℕ => f (Real.log (kSeq M : ℝ) / Real.log 2 + α) -
        f (Real.log (kSeq M : ℝ) / Real.log 2)) atTop (𝓝 0) :=
      hf_diff.comp hk_top
    have hcomp_t : Tendsto (fun M : ℕ => f (Real.log (kSeq M : ℝ) / Real.log 2 + α) -
        f (Real.log (kSeq M : ℝ) / Real.log 2)) atTop (𝓝 (f (t + α) - f t)) := by
      have h1 : Tendsto (fun M : ℕ => f ((Real.log (kSeq M : ℝ) / Real.log 2 - (M : ℝ)) + α) -
          f (Real.log (kSeq M : ℝ) / Real.log 2 - (M : ℝ))) atTop (𝓝 (f (t + α) - f t)) :=
        (hf_cont.continuousAt.tendsto.comp (harg.add_const α)).sub
          (hf_cont.continuousAt.tendsto.comp harg)
      refine h1.congr fun M => ?_
      have hper_M : ∀ u : ℝ, f (u + (M : ℝ)) = f u := by
        intro u
        have hz := periodic_zsmul hf_per1 u (M : ℤ)
        simpa using hz
      have e1 := hper_M ((Real.log (kSeq M : ℝ) / Real.log 2 - (M : ℝ)) + α)
      have e2 := hper_M (Real.log (kSeq M : ℝ) / Real.log 2 - (M : ℝ))
      have ea : Real.log (kSeq M : ℝ) / Real.log 2 - (M : ℝ) + α + (M : ℝ) =
          Real.log (kSeq M : ℝ) / Real.log 2 + α := by ring
      have eb : Real.log (kSeq M : ℝ) / Real.log 2 - (M : ℝ) + (M : ℝ) =
          Real.log (kSeq M : ℝ) / Real.log 2 := by ring
      rw [ea] at e1
      rw [eb] at e2
      rw [e1, e2]
    exact sub_eq_zero.mp (tendsto_nhds_unique hcomp_t hcomp_zero)
  have hf_const : ∀ x : ℝ, f x = f 0 :=
    const_of_two_periods hf_cont hf_per1 hf_perA irrational_log3_div_log2
  set C : ℝ := f 0
  have hC_pos : 0 < C := hf_pos 0
  have hq_lim : Tendsto q atTop (𝓝 C) := by
    have h0 : Tendsto (fun k : ℕ => (q k - f (Real.log (k : ℝ) / Real.log 2)) + C)
        atTop (𝓝 (0 + C)) := hq_sub.add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr fun k => ?_
    rw [hf_const]
    ring
  refine ⟨C, hC_pos, ?_⟩
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  have hq_ev : ∀ᶠ k : ℕ in atTop, |q k - C| ≤ c * C := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hq_lim (c * C) (mul_pos hc hC_pos)
    exact eventually_atTop.mpr ⟨K, fun k hk => le_of_lt (by simpa [Real.dist_eq] using hK k hk)⟩
  filter_upwards [hq_ev, eventually_ge_atTop 2] with k hqk hk2
  let g : ℝ := (k : ℝ) ^ (-Green87.δ) * (Real.log (k : ℝ)) ^ (-(3 / 2 : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hg_pos : 0 < g :=
    mul_pos (Real.rpow_pos_of_pos hk_pos _) (Real.rpow_pos_of_pos (Real.log_pos hk1) _)
  have hp_eq : p k = q k * g := by
    simp only [q, g]
    exact (div_mul_cancel₀ _ (ne_of_gt hg_pos)).symm
  have hnorm : ‖(p - fun k : ℕ => C * (k : ℝ) ^ (-Green87.δ) * (Real.log (k : ℝ)) ^ (-(3 / 2 : ℝ))) k‖ =
      ‖p k - C * g‖ := by
    simp only [Pi.sub_apply, g, mul_assoc]
  have hrhs : c * ‖C * (k : ℝ) ^ (-Green87.δ) * (Real.log (k : ℝ)) ^ (-(3 / 2 : ℝ))‖ =
      c * ‖C * g‖ := by
    simp only [g, mul_assoc]
  rw [hnorm, hrhs]
  calc ‖p k - C * g‖
      = |(q k - C) * g| := by rw [hp_eq, Real.norm_eq_abs]; ring_nf
    _ = |q k - C| * |g| := abs_mul _ _
    _ ≤ (c * C) * |g| := mul_le_mul_of_nonneg_right hqk (abs_nonneg g)
    _ = c * ‖C * g‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos hC_pos hg_pos), abs_of_pos hg_pos]
        ring

end OMA.R_Green87_green_87_asymptotic_R1