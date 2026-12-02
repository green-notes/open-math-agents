import OMAReductions.R_oeis_a235709_R1

open OMA.S_oeis_a235709

private def isPrime700 (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 26).all (fun d => d * d > p || p % d != 0)

private theorem isPrime700_iff {p : ℕ} (hp700 : p ≤ 700) :
    isPrime700 p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrime700, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    by_contra hnp
    have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hm_dvd := Nat.minFac_dvd p
    have hm_sq : p.minFac * p.minFac ≤ p := by
      simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
    have hm_lt : p.minFac < 28 := by nlinarith
    have hm_mem : p.minFac ∈ List.range' 2 26 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
    have hc := h.2 p.minFac hm_mem
    have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
    rcases hc with hgt | hne
    · omega
    · exact hne hmod
  · intro hp
    simp only [isPrime700, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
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

private def wits235709 : List (ℕ × ℕ × ℕ) :=
  [ (11, 2, 5), (13, 2, 4), (17, 7, 5), (19, 3, 8), (23, 2, 7), (29, 3, 6), (31, 3, 10), (37, 2, 15), (41, 5, 20), (43, 5, 17), (47, 2, 12), (53, 3, 22), (59, 2, 11), (61, 2, 8), (67, 7, 23), (71, 2, 28), (73, 2, 21), (79, 5, 30), (83, 2, 13), (89, 23, 1), (97, 2, 10), (101, 5, 43), (103, 3, 25), (107, 2, 18), (109, 2, 49), (113, 3, 32), (127, 5, 44), (131, 2, 38), (137, 3, 12), (139, 3, 29), (149, 3, 56), (151, 5, 22), (157, 2, 72), (163, 11, 55), (167, 2, 62), (173, 5, 66), (179, 2, 19), (181, 2, 33), (191, 2, 24), (193, 2, 14), (197, 3, 91), (199, 3, 87), (211, 11, 88), (223, 3, 26), (227, 2, 50), (229, 2, 71), (233, 3, 70), (239, 2, 106), (241, 2, 56), (251, 2, 76), (257, 5, 51), (263, 2, 23), (269, 7, 76), (271, 3, 121), (277, 2, 130), (281, 3, 102), (283, 3, 63), (293, 5, 18), (307, 3, 43), (311, 2, 25), (313, 2, 83), (317, 3, 18), (331, 5, 32), (337, 2, 45), (347, 2, 95), (349, 2, 165), (353, 7, 132), (359, 2, 163), (367, 3, 47), (373, 2, 131), (379, 7, 49), (383, 2, 159), (389, 3, 120), (397, 2, 20), (401, 3, 85), (409, 2, 168), (419, 2, 29), (421, 2, 74), (431, 2, 36), (433, 2, 51), (439, 3, 165), (443, 2, 171), (449, 3, 160), (457, 2, 145), (461, 11, 184), (463, 5, 53), (467, 2, 166), (479, 2, 31), (487, 5, 121), (491, 2, 113), (499, 5, 55), (503, 2, 232), (509, 7, 104), (521, 5, 97), (523, 3, 141), (541, 2, 57), (547, 7, 180), (557, 3, 243), (563, 2, 121), (569, 3, 24), (571, 5, 131), (577, 2, 138), (587, 2, 42), (593, 5, 140), (599, 2, 188), (601, 2, 115), (607, 3, 282), (613, 2, 294), (617, 3, 161), (619, 3, 61), (631, 5, 250), (641, 3, 76), (643, 3, 44), (647, 2, 122), (653, 3, 230), (659, 2, 176), (661, 2, 63), (673, 2, 26), (677, 7, 169), (683, 2, 37), (691, 3, 207) ]

private def ok235709 (w : ℕ × ℕ × ℕ) : Bool :=
  let (p, q, x) := w
  q < p && q ≤ 23 && isPrime700 q &&
    (2 ^ q - 1) % p != 0 && (x ^ 2) % p == (2 ^ q - 1) % p

private theorem wits_fst :
    wits235709.map Prod.fst = (List.range' 8 693).filter isPrime700 := by
  set_option maxRecDepth 4096 in
  decide

private theorem wits_ok : wits235709.all ok235709 = true := by
  set_option maxRecDepth 4096 in
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a235709_R1.H1 := by
  intro p hp700 hp hp7
  have hm : p ∈ (List.range' 8 693).filter isPrime700 := by
    rw [List.mem_filter, List.mem_range']
    exact ⟨⟨p - 8, by omega, by omega⟩, (isPrime700_iff hp700).mpr hp⟩
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨p', q, x⟩, ht, hEq⟩ := hm
  dsimp at hEq
  rcases hEq with rfl
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [ok235709, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨hqp, hqle⟩, hq_ok⟩, hndvd⟩, hmod⟩
  refine ⟨q, (isPrime700_iff (by omega)).mp hq_ok, hqp, ?_, x, hmod⟩
  intro hdvd
  exact hndvd (Nat.mod_eq_zero_of_dvd hdvd)
