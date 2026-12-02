import OMAReductions.R_oeis_a113604_R1

open OMA.S_oeis_a113604

private def isPrime320 (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 18).all (fun d => d * d > p || p % d != 0)

private theorem isPrime320_sound {p : ℕ} (hp320 : p ≤ 320) (h : isPrime320 p = true) :
    p.Prime := by
  simp only [isPrime320, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
  have hm_lt : p.minFac < 20 := by nlinarith
  have hm_mem : p.minFac ∈ List.range' 2 18 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod

private def wits113604 : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 2), (2, 0, 2), (4, 3, 23), (5, 0, 5), (7, 0, 7), (8, 2, 23), (10, 1, 11), (11, 0, 11), (13, 0, 13), (14, 1, 19), (16, 1, 23), (17, 0, 17), (19, 0, 19), (20, 4, 41), (22, 3, 41), (23, 0, 23), (25, 2, 37), (26, 2, 41), (28, 7, 101), (29, 0, 29), (31, 0, 31), (32, 1, 37), (34, 1, 41), (35, 1, 43), (37, 0, 37), (38, 6, 101), (40, 3, 59), (41, 0, 41), (43, 0, 43), (44, 2, 59), (46, 2, 67), (47, 0, 47), (49, 5, 101), (50, 4, 89), (52, 1, 59), (53, 0, 53), (55, 3, 89), (56, 1, 67), (58, 1, 71), (59, 0, 59), (61, 0, 61), (62, 4, 101), (64, 6, 127), (65, 2, 89), (67, 0, 67), (68, 3, 103), (70, 3, 101), (71, 0, 71), (73, 0, 73), (74, 5, 127), (76, 1, 89), (77, 2, 101), (79, 0, 79), (80, 3, 109), (82, 2, 103), (83, 0, 83), (85, 4, 127), (86, 2, 101), (88, 2, 109), (89, 0, 89), (91, 1, 101), (92, 1, 103), (94, 1, 107), (95, 1, 109), (97, 0, 97), (98, 3, 127), (100, 1, 101), (101, 0, 101), (103, 0, 103), (104, 1, 109), (106, 1, 113), (107, 0, 107), (109, 0, 109), (110, 4, 131), (112, 3, 131), (113, 0, 113), (115, 2, 127), (116, 2, 131), (118, 2, 139), (119, 4, 149), (121, 7, 179), (122, 1, 127), (124, 1, 131), (125, 6, 179), (127, 0, 127), (128, 1, 139), (130, 3, 149), (131, 0, 131), (133, 5, 179), (134, 2, 149), (136, 2, 157), (137, 0, 137), (139, 0, 139), (140, 4, 179), (142, 1, 149), (143, 1, 151), (145, 3, 179), (146, 1, 157), (148, 4, 199), (149, 0, 149), (151, 0, 151), (152, 2, 167), (154, 7, 227), (155, 2, 179), (157, 0, 157), (158, 3, 193), (160, 1, 167), (161, 3, 199), (163, 0, 163), (164, 6, 227), (166, 1, 179), (167, 0, 167), (169, 2, 199), (170, 5, 229), (172, 2, 193), (173, 0, 173), (175, 5, 227), (176, 14, 317), (178, 4, 229), (179, 0, 179), (181, 0, 181), (182, 1, 193), (184, 1, 197), (185, 1, 199), (187, 4, 229), (188, 4, 227), (190, 13, 317), (191, 0, 191), (193, 0, 193), (194, 3, 229), (196, 3, 227), (197, 0, 197), (199, 0, 199), (200, 12, 317)]

private def ok113604 (t : ℕ × ℕ × ℕ) : Bool :=
  let (n, k, p) := t
  f^[k] n == p && p ≤ 320 && isPrime320 p

private theorem wits_fst :
    wits113604.map Prod.fst = (List.range' 1 200).filter (fun n => n % 3 != 0) := by
  set_option maxRecDepth 4096 in
  decide

private theorem wits_ok : wits113604.all ok113604 = true := by
  set_option maxRecDepth 4096 in
  decide

theorem OMA.solution : OMA.R_oeis_a113604_R1.H1 := by
  intro n hn1 hn2 hvan
  by_contra hndvd
  have hmod : n % 3 ≠ 0 := by omega
  have hm : n ∈ (List.range' 1 200).filter (fun n => n % 3 != 0) := by
    rw [List.mem_filter]
    refine ⟨List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩, ?_⟩
    simp [hmod]
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨n', k, p⟩, ht, hEq⟩ := hm
  dsimp at hEq
  rcases hEq with rfl
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [ok113604, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hiter, hp320⟩, hp_ok⟩
  have hp_prime : (f^[k] n').Prime := by
    rw [hiter]
    exact isPrime320_sound hp320 hp_ok
  exact hvan k hp_prime
