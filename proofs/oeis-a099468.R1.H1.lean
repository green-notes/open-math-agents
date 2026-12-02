import OMAReductions.R_oeis_a099468_R1

open OMA.S_oeis_a099468

private def isPrime800 (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 28).all (fun d => d * d > p || p % d != 0)

private theorem isPrime800_sound {p : ℕ} (hp800 : p ≤ 800) (h : isPrime800 p = true) :
    p.Prime := by
  simp only [isPrime800, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
  have hm_lt : p.minFac < 30 := by nlinarith
  have hm_mem : p.minFac ∈ List.range' 2 28 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod

private def wits099468 : List (ℕ × ℕ) :=
  [ (3, 0), (5, 0), (7, 0), (9, 2), (11, 0), (13, 0), (15, 2), (17, 0), (19, 0), (23, 0), (25, 2), (27, 2), (29, 0), (31, 0), (33, 2), (35, 3), (37, 0), (39, 2), (41, 0), (43, 0), (47, 0), (49, 2), (53, 0), (55, 2), (57, 2), (59, 0), (61, 0), (63, 2), (65, 4), (67, 0), (69, 2), (71, 0), (73, 0), (75, 2), (77, 3), (79, 0), (83, 0), (85, 2), (87, 5), (89, 0), (91, 3), (93, 2), (95, 3), (97, 0), (99, 2), (101, 0), (103, 0), (105, 2), (107, 0), (109, 0), (111, 5), (113, 0), (115, 3), (117, 5), (119, 3), (121, 6), (123, 2), (125, 3), (127, 0), (129, 8), (131, 0), (133, 2), (135, 2), (137, 0), (139, 0), (141, 5), (143, 4), (145, 2), (147, 2), (149, 0), (151, 0), (153, 2), (155, 3), (157, 0), (159, 2), (161, 3), (163, 0), (165, 8), (167, 0), (169, 2), (171, 5), (173, 0), (175, 2), (177, 2), (179, 0), (181, 0), (183, 5), (185, 3), (187, 2), (189, 2), (191, 0), (193, 0), (195, 2), (197, 0), (199, 0), (201, 5), (203, 4), (205, 4), (207, 2), (209, 4), (211, 0), (215, 3), (217, 3), (219, 2), (221, 3), (223, 0), (225, 2), (227, 0), (229, 0), (231, 5), (233, 0), (235, 2), (237, 2), (239, 0), (241, 0), (243, 5), (245, 3), (247, 2), (251, 0), (253, 2), (255, 8), (257, 0), (259, 2), (261, 8), (263, 0), (265, 2), (267, 2), (269, 0), (271, 0), (273, 2), (275, 7), (277, 0), (279, 2), (281, 0), (283, 0), (285, 8), (287, 4), (289, 2), (291, 5), (293, 0), (295, 3), (297, 5), (299, 3), (301, 3), (303, 2), (305, 3), (307, 0), (309, 2), (311, 0), (313, 0), (317, 0), (319, 3), (321, 8), (323, 4), (325, 3), (327, 2), (329, 4), (331, 0), (333, 2), (335, 3), (337, 0), (339, 5), (341, 3), (343, 2), (345, 2), (347, 0), (349, 0), (351, 8), (353, 0), (355, 2), (357, 5), (359, 0), (361, 3), (363, 2), (365, 4), (367, 0), (369, 2), (371, 3), (373, 0), (375, 2), (377, 3), (379, 0), (381, 5), (383, 0), (385, 2), (387, 8), (389, 0), (391, 5), (393, 2), (395, 4), (397, 0), (399, 5) ]

private def ok099468 (w : ℕ × ℕ) : Bool :=
  let v := m w.1 w.2
  v < 2 * w.1 && v ≤ 800 && isPrime800 v

private theorem wits_fst :
    wits099468.map Prod.fst =
      (List.range' 1 400).filter (fun n => n % 2 == 1 && n != 1 && n != 21 && n != 45 && n != 51 && n != 81 && n != 213 && n != 249 && n != 315) := by
  set_option maxRecDepth 4096 in
  decide

private theorem wits_ok : wits099468.all ok099468 = true := by
  set_option maxRecDepth 4096 in
  decide

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := by
  intro n hn400 hodd hgood
  by_contra hnot
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hodd (by decide))
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have h1 : n ≠ 1 := fun h => hnot (by subst h; decide)
  have h21 : n ≠ 21 := fun h => hnot (by subst h; decide)
  have h45 : n ≠ 45 := fun h => hnot (by subst h; decide)
  have h51 : n ≠ 51 := fun h => hnot (by subst h; decide)
  have h81 : n ≠ 81 := fun h => hnot (by subst h; decide)
  have h213 : n ≠ 213 := fun h => hnot (by subst h; decide)
  have h249 : n ≠ 249 := fun h => hnot (by subst h; decide)
  have h315 : n ≠ 315 := fun h => hnot (by subst h; decide)
  have hm : n ∈ (List.range' 1 400).filter (fun n => n % 2 == 1 && n != 1 && n != 21 && n != 45 && n != 51 && n != 81 && n != 213 && n != 249 && n != 315) := by
    rw [List.mem_filter]
    refine ⟨List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩, ?_⟩
    simp [hmod, h1, h21, h45, h51, h81, h213, h249, h315]
  rw [← wits_fst, List.mem_map] at hm
  obtain ⟨⟨n', k⟩, ht, hEq⟩ := hm
  dsimp at hEq
  subst hEq
  have hok := (List.all_eq_true.mp wits_ok) _ ht
  simp only [ok099468, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hgood k hok.1.1 (isPrime800_sound hok.1.2 hok.2)
