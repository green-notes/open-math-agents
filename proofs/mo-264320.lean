import OMAStatements.S_mo_264320

namespace OMA.S_mo_264320

open scoped Classical Pointwise

private lemma edgeOrbit_mem_self {n : ℕ} (g : G n) (e : Chord n) :
    e ∈ edgeOrbit g e := by
  unfold edgeOrbit
  rw [Set.Finite.mem_toFinset]
  exact MulAction.mem_orbit_self e

private lemma edgeOrbit_eq_of_mem {n : ℕ} (g : G n) {e₁ e₂ : Chord n}
    (h : e₁ ∈ edgeOrbit g e₂) : edgeOrbit g e₁ = edgeOrbit g e₂ := by
  unfold edgeOrbit at h ⊢
  rw [Set.Finite.mem_toFinset] at h
  ext x
  simp only [Set.Finite.mem_toFinset]
  exact MulAction.orbit_eq_iff.mpr h ▸ Iff.rfl

private lemma edgeOrbits_pairwiseDisjoint {n : ℕ} (g : G n) :
    (edgeOrbits g : Set (Finset (Chord n))).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne
  rw [Finset.mem_coe] at hO₁ hO₂
  unfold edgeOrbits at hO₁ hO₂
  rw [Finset.mem_image] at hO₁ hO₂
  obtain ⟨e₁, _, rfl⟩ := hO₁
  obtain ⟨e₂, _, rfl⟩ := hO₂
  rw [Function.onFun, id_eq, Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rw [← edgeOrbit_eq_of_mem g hx₁, ← edgeOrbit_eq_of_mem g hx₂]

private lemma edgeOrbit_smul_mem {n : ℕ} (g : G n) {e x : Chord n}
    (hx : x ∈ edgeOrbit g e) : g • x ∈ edgeOrbit g e := by
  unfold edgeOrbit at hx ⊢
  rw [Set.Finite.mem_toFinset] at hx ⊢
  rw [MulAction.mem_orbit_iff] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨⟨g, Subgroup.mem_zpowers g⟩ * k, ?_⟩
  rw [mul_smul, hk]
  rfl

private lemma edgeOrbit_inv_smul_mem {n : ℕ} (g : G n) {e x : Chord n}
    (hx : x ∈ edgeOrbit g e) : g⁻¹ • x ∈ edgeOrbit g e := by
  unfold edgeOrbit at hx ⊢
  rw [Set.Finite.mem_toFinset] at hx ⊢
  rw [MulAction.mem_orbit_iff] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨⟨g, Subgroup.mem_zpowers g⟩⁻¹ * k, ?_⟩
  rw [mul_smul, hk]
  rfl

private lemma edgeOrbit_subset_of_mem_fixed {n : ℕ} (g : G n)
    (D : MulAction.fixedBy (Diagram n) g) {e : Chord n} (he : e ∈ D.1.1) :
    edgeOrbit g e ⊆ D.1.1 := by
  intro x hx
  unfold edgeOrbit at hx
  rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff] at hx
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp k.2
  have hzpow : ∀ z : ℤ, (g ^ z) • D.1 = D.1 := by
    intro z
    have hfix : g • D.1 = D.1 := D.2
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add g (k : ℤ) 1, zpow_one, mul_smul, hfix, ih]
    | pred k ih =>
      have hinv : g⁻¹ • D.1 = D.1 := by
        calc g⁻¹ • D.1 = g⁻¹ • (g • D.1) := by rw [hfix]
          _ = D.1 := inv_smul_smul g D.1
      rw [sub_eq_add_neg, zpow_add g (-k : ℤ) (-1), zpow_neg_one, mul_smul, hinv, ih]
  have hD : (g ^ m) • D.1.1 = D.1.1 := by
    have := congrArg Subtype.val (hzpow m)
    exact this
  rw [← hD]
  change (k : G n) • e ∈ (g ^ m) • D.1.1
  rw [← hm]
  exact Finset.smul_mem_smul_finset he

private lemma allOnce_apply {n : ℕ} (v : V n) : allOnce n v = 1 := by
  unfold allOnce
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [hw]
  · intro hv
    exact (hv (Finset.mem_univ v)).elim

private lemma ends_apply {n : ℕ} (e : Chord n) (v : V n) :
    ends e v = if v ∈ e.val then 1 else 0 := by
  unfold ends
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hv : v ∈ e.val
  · rw [Finset.sum_eq_single v]
    · simp [hv]
    · intro w _ hw
      simp [hw]
    · intro hnot
      exact (hnot hv).elim
  · rw [Finset.sum_eq_zero]
    · simp [hv]
    · intro w hw
      have hwv : w ≠ v := fun h => hv (h ▸ hw)
      simp [hwv]

private lemma sum_ends_biUnion_apply {n : ℕ} (g : G n)
    (S : Finset (Finset (Chord n))) (hS : S ⊆ edgeOrbits g) (v : V n) :
    (∑ O ∈ S, ∑ e ∈ O, ends e) v = (S.biUnion id).sum (fun e => ends e v) := by
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  have hsub : ∀ O ∈ S, (∑ e ∈ O, ends e) v = ∑ e ∈ O, ends e v := by
    intro O _
    rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_congr rfl hsub]
  have hdisj : (S : Set (Finset (Chord n))).PairwiseDisjoint id :=
    (edgeOrbits_pairwiseDisjoint g).subset hS
  exact (Finset.sum_biUnion hdisj).symm

private lemma prod_one_add_monomial {α σ : Type*} [DecidableEq α]
    (s : Finset α) (f : α → σ →₀ ℕ) :
    ∏ a ∈ s, (1 + MvPolynomial.monomial (f a) (1 : ℕ)) =
      ∑ S ∈ s.powerset, MvPolynomial.monomial (∑ a ∈ S, f a) (1 : ℕ) := by
  rw [Finset.prod_one_add]
  have hprod : ∀ S : Finset α,
      ∏ a ∈ S, MvPolynomial.monomial (f a) (1 : ℕ) =
        MvPolynomial.monomial (∑ a ∈ S, f a) (1 : ℕ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]
  exact Finset.sum_congr rfl fun S _ => hprod S

private lemma fixedCoefficient_eq_card_powerset {n : ℕ} (g : G n) :
    fixedCoefficient g =
      ((edgeOrbits g).powerset.filter fun S =>
        ∑ O ∈ S, ∑ e ∈ O, ends e = allOnce n).card := by
  unfold fixedCoefficient
  rw [prod_one_add_monomial, MvPolynomial.coeff_sum]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [MvPolynomial.coeff_monomial]

private lemma fixedCoefficient_eq_card_fixedBy {n : ℕ} (g : G n) :
    fixedCoefficient g = Fintype.card (MulAction.fixedBy (Diagram n) g) := by
  rw [fixedCoefficient_eq_card_powerset, ← Fintype.card_coe]
  let LHS := {S : Finset (Finset (Chord n)) //
    S ⊆ edgeOrbits g ∧ ∑ O ∈ S, ∑ e ∈ O, ends e = allOnce n}
  have hcardL : Fintype.card
      (↥((edgeOrbits g).powerset.filter fun S =>
        ∑ O ∈ S, ∑ e ∈ O, ends e = allOnce n)) = Fintype.card LHS := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun S =>
          ⟨S.1, Finset.mem_powerset.mp (Finset.mem_filter.mp S.2).1,
            (Finset.mem_filter.mp S.2).2⟩
        invFun := fun S =>
          ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr S.2.1, S.2.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  rw [hcardL]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun S => ⟨⟨S.1.biUnion id, ?_⟩, ?_⟩
      invFun := fun D => ⟨(edgeOrbits g).filter (fun O => O ⊆ D.1.1), ?_, ?_⟩
      left_inv := fun S => ?_
      right_inv := fun D => ?_ }
  · intro v
    have hv := congrArg (fun f : V n →₀ ℕ => f v) S.2.2
    rw [sum_ends_biUnion_apply g S.1 S.2.1 v, allOnce_apply v] at hv
    have hcard : ((S.1.biUnion id).filter fun e => v ∈ e.val).card = 1 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hsub : ∀ e ∈ S.1.biUnion id, (if v ∈ e.val then 1 else 0) = ends e v :=
        fun e _ => (ends_apply e v).symm
      rw [Finset.sum_congr rfl hsub]
      exact hv
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
    refine ⟨e, ?_, ?_⟩
    · have hm : e ∈ (S.1.biUnion id).filter fun e => v ∈ e.val := by
        rw [he]; exact Finset.mem_singleton_self e
      exact Finset.mem_filter.mp hm
    · intro f hf
      have hm : f ∈ (S.1.biUnion id).filter fun e => v ∈ e.val :=
        Finset.mem_filter.mpr hf
      rw [he] at hm
      exact Finset.mem_singleton.mp hm
  · apply Subtype.ext
    change g • (S.1.biUnion id) = S.1.biUnion id
    ext e
    constructor
    · intro he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp he
      rw [Finset.mem_biUnion] at hx ⊢
      obtain ⟨O, hOS, hxO⟩ := hx
      have hO : O ∈ edgeOrbits g := S.2.1 hOS
      unfold edgeOrbits at hO
      obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp hO
      exact ⟨edgeOrbit g e₀, hOS, edgeOrbit_smul_mem g hxO⟩
    · intro he
      rw [Finset.mem_biUnion] at he
      obtain ⟨O, hOS, heO⟩ := he
      have hO : O ∈ edgeOrbits g := S.2.1 hOS
      unfold edgeOrbits at hO
      obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp hO
      refine Finset.mem_smul_finset.mpr ⟨g⁻¹ • e, ?_, smul_inv_smul g e⟩
      rw [Finset.mem_biUnion]
      exact ⟨edgeOrbit g e₀, hOS, edgeOrbit_inv_smul_mem g heO⟩
  · exact Finset.filter_subset _ _
  · ext v
    rw [sum_ends_biUnion_apply g _ (Finset.filter_subset _ _) v, allOnce_apply v]
    have hbiU : ((edgeOrbits g).filter fun O => O ⊆ D.1.1).biUnion id = D.1.1 := by
      ext e
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨O, hO, heO⟩
        exact (Finset.mem_filter.mp hO).2 heO
      · intro heD
        refine ⟨edgeOrbit g e, Finset.mem_filter.mpr ⟨?_, ?_⟩, edgeOrbit_mem_self g e⟩
        · unfold edgeOrbits
          exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
        · exact edgeOrbit_subset_of_mem_fixed g D heD
    rw [hbiU]
    have huniq : ∃! e : Chord n, e ∈ D.1.1 ∧ v ∈ e.val := D.1.2 v
    obtain ⟨e₀, he₀, huni⟩ := huniq
    have hcard : (D.1.1.filter fun e => v ∈ e.val).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨e₀, ?_⟩
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => huni e h, fun h => h ▸ he₀⟩
    rw [Finset.card_eq_sum_ones, Finset.sum_filter] at hcard
    exact (Finset.sum_congr rfl fun e _ => ends_apply e v).trans hcard
  · apply Subtype.ext
    ext O
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hO, hOsub⟩
      unfold edgeOrbits at hO
      obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp hO
      have he₀ : e₀ ∈ (S.1.biUnion id) := hOsub (edgeOrbit_mem_self g e₀)
      rw [Finset.mem_biUnion] at he₀
      obtain ⟨O', hO'S, he₀O'⟩ := he₀
      have hO' : O' ∈ edgeOrbits g := S.2.1 hO'S
      unfold edgeOrbits at hO'
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hO'
      have heq : edgeOrbit g e₀ = edgeOrbit g e₁ := edgeOrbit_eq_of_mem g he₀O'
      rw [heq]
      exact hO'S
    · intro hOS
      refine ⟨S.2.1 hOS, fun e he => ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨O, hOS, he⟩
  · apply Subtype.ext
    apply Subtype.ext
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨O, hO, heO⟩
      exact (Finset.mem_filter.mp hO).2 heO
    · intro heD
      refine ⟨edgeOrbit g e, Finset.mem_filter.mpr ⟨?_, ?_⟩, edgeOrbit_mem_self g e⟩
      · unfold edgeOrbits
        exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
      · exact edgeOrbit_subset_of_mem_fixed g D heD

private lemma card_dihedralGroup (m : ℕ) [NeZero m] :
    Fintype.card (DihedralGroup m) = 2 * m := by
  have heqv : DihedralGroup m ≃ ZMod m ⊕ ZMod m :=
    { toFun := fun g => match g with | .r i => Sum.inl i | .sr i => Sum.inr i
      invFun := fun s => match s with | Sum.inl i => .r i | Sum.inr i => .sr i
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [Fintype.card_congr heqv, Fintype.card_sum, ZMod.card, two_mul]

private lemma main_aux (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) =
      (∑ g : G n, fixedCoefficient g) / (2 * size n) := by
  let _ : NeZero (size n) := ⟨by unfold size; omega⟩
  let _ : Fintype (Quotient (MulAction.orbitRel (G n) (Diagram n))) := Fintype.ofFinite _
  have hburnside :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G n) (Diagram n)
  have hcardG : Fintype.card (G n) = 2 * size n := card_dihedralGroup (size n)
  have hpos : 0 < 2 * size n := by unfold size; omega
  have hsum : ∑ g : G n, fixedCoefficient g =
      Fintype.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) * (2 * size n) := by
    calc ∑ g : G n, fixedCoefficient g
        = ∑ g : G n, Fintype.card (MulAction.fixedBy (Diagram n) g) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          exact fixedCoefficient_eq_card_fixedBy g
      _ = Fintype.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) *
            Fintype.card (G n) := hburnside
      _ = Fintype.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) * (2 * size n) := by
          rw [hcardG]
  rw [Nat.card_eq_fintype_card, hsum, Nat.mul_div_cancel _ hpos]

end OMA.S_mo_264320

theorem OMA.solution : type_of% @OMA.S_mo_264320.main :=
  OMA.S_mo_264320.main_aux
