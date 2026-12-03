import OMAReductions.R_arxiv_2501_07319_R1

-- Step arxiv-2501.07319.R1.H1: hypothesis H1 of reduction arxiv-2501.07319.R1
-- Proof of persistence of associated primes of powers of edge ideals
-- (Martinez-Bernal, Morey, Villarreal 2012) via Tutte's theorem on vertex blowups.

open OMA.S_arxiv_2501_07319

private def IsEdgeSum {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (c : Fin n →₀ ℕ) : Prop :=
  ∃ L : List (Fin n × Fin n), L.length = m ∧ (∀ p ∈ L, G.Adj p.1 p.2) ∧
    ((L.map (fun p => Finsupp.single p.1 1 + Finsupp.single p.2 1)).sum : Fin n →₀ ℕ) = c

private lemma edgeIdeal_eq_span_pairs {n : ℕ} (K : Type) [Field K] (G : SimpleGraph (Fin n)) :
    edgeIdeal K G = Ideal.span
      {f | ∃ p : Fin n × Fin n, G.Adj p.1 p.2 ∧
        f = MvPolynomial.monomial (Finsupp.single p.1 1 + Finsupp.single p.2 1) (1 : K)} := by
  unfold edgeIdeal
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨(u, v), huv, ?_⟩
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    refine ⟨u, v, huv, ?_⟩
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]

private lemma pow_edgeIdeal_eq_span {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) (m : ℕ) :
    (edgeIdeal K G) ^ m = Ideal.span
      {f | ∃ c : Fin n →₀ ℕ, IsEdgeSum G m c ∧ f = MvPolynomial.monomial c (1 : K)} := by
  induction m with
  | zero =>
    rw [pow_zero]
    have hset : {f : MvPolynomial (Fin n) K | ∃ c : Fin n →₀ ℕ, IsEdgeSum G 0 c ∧
        f = MvPolynomial.monomial c (1 : K)} = {1} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, ⟨L, hlen, -, hsum⟩, rfl⟩
        have hL : L = [] := List.eq_nil_of_length_eq_zero hlen
        subst hL
        simp only [List.map_nil, List.sum_nil] at hsum
        subst hsum
        simp
      · rintro rfl
        exact ⟨0, ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), rfl⟩, by simp⟩
    rw [hset, Ideal.span_singleton_one, Ideal.one_eq_top]
  | succ m ih =>
    rw [pow_succ', ih, edgeIdeal_eq_span_pairs, Ideal.span_mul_span']
    congr 1
    ext f
    simp only [Set.mem_mul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨c, ⟨L, hlen, hL, hsum⟩, rfl⟩, rfl⟩
      refine ⟨Finsupp.single p.1 1 + Finsupp.single p.2 1 + c,
        ⟨p :: L, by simp [hlen], fun q hq => ?_, by simp [hsum]⟩, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · exact hL q hq'
      · rw [MvPolynomial.monomial_mul, mul_one]
    · rintro ⟨c, ⟨L, hlen, hL, hsum⟩, rfl⟩
      cases L with
      | nil => simp at hlen
      | cons p L' =>
        simp only [List.length_cons, Nat.succ.injEq, List.map_cons, List.sum_cons] at hlen hsum
        refine ⟨MvPolynomial.monomial (Finsupp.single p.1 1 + Finsupp.single p.2 1) (1 : K),
          ⟨p, hL p (by simp), rfl⟩,
          MvPolynomial.monomial (L'.map (fun q => Finsupp.single q.1 1 + Finsupp.single q.2 1)).sum (1 : K),
          ⟨_, ⟨L', hlen, fun q hq => hL q (by simp [hq]), rfl⟩, rfl⟩, ?_⟩
        rw [MvPolynomial.monomial_mul, mul_one, hsum]

private lemma mem_pow_edgeIdeal_iff {n : ℕ} {K : Type} [Field K]
    (G : SimpleGraph (Fin n)) (m : ℕ) (f : MvPolynomial (Fin n) K) :
    f ∈ (edgeIdeal K G) ^ m ↔ ∀ b ∈ f.support, ∃ c : Fin n →₀ ℕ, IsEdgeSum G m c ∧ c ≤ b := by
  rw [pow_edgeIdeal_eq_span]
  constructor
  · intro hf
    let J : Ideal (MvPolynomial (Fin n) K) :=
      { carrier := {g | ∀ b ∈ g.support, ∃ c, IsEdgeSum G m c ∧ c ≤ b}
        zero_mem' := fun b hb => by simp at hb
        add_mem' := fun {g₁ g₂} hg₁ hg₂ b hb => by
          rcases Finset.mem_union.mp (MvPolynomial.support_add hb) with h1 | h2
          · exact hg₁ b h1
          · exact hg₂ b h2
        smul_mem' := fun h {g} hg b hb => by
          obtain ⟨x, -, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul h g hb)
          obtain ⟨c, hc, hle⟩ := hg y hy
          exact ⟨c, hc, le_trans hle le_add_self⟩ }
    have hle : Ideal.span
        {g : MvPolynomial (Fin n) K | ∃ c, IsEdgeSum G m c ∧ g = MvPolynomial.monomial c (1 : K)} ≤ J := by
      apply Ideal.span_le.mpr
      rintro g ⟨c, hc, rfl⟩ b hb
      have hbc : b = c := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
      exact ⟨c, hc, hbc ▸ le_rfl⟩
    exact hle hf
  · intro hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    apply Ideal.sum_mem
    intro b hb
    obtain ⟨c, hc, hle⟩ := hf b hb
    have hmul : MvPolynomial.monomial b (f.coeff b) =
        MvPolynomial.monomial (b - c) (f.coeff b) * MvPolynomial.monomial c (1 : K) := by
      rw [MvPolynomial.monomial_mul, mul_one, tsub_add_cancel_of_le hle]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, hc, rfl⟩)

private abbrev BlowupVert {n : ℕ} (b : Fin n → ℕ) := Σ v : Fin n, Fin (b v)

private abbrev blowupGraph {n : ℕ} (G : SimpleGraph (Fin n)) (b : Fin n → ℕ) :
    SimpleGraph (BlowupVert b) where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun x h => G.ne_of_adj h rfl⟩

private def HasMatchingSize {W : Type*} (H : SimpleGraph W) (m : ℕ) : Prop :=
  ∃ M : H.Subgraph, M.IsMatching ∧ 2 * m ≤ M.verts.ncard

private lemma hasMatchingSize_of_list {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (L : List (Fin n × Fin n)) (b : Fin n → ℕ),
      (∀ p ∈ L, G.Adj p.1 p.2) →
      (∀ v, ((L.map (fun p => Finsupp.single p.1 1 + Finsupp.single p.2 1)).sum : Fin n →₀ ℕ) v ≤ b v) →
      ∃ M : (blowupGraph G b).Subgraph, M.IsMatching ∧ M.verts.ncard = 2 * L.length
  | [], b, _, _ =>
    ⟨⊥, fun _ hv => by simp at hv, by simp⟩
  | (u, v) :: L', b, hL, hb => by
    have huv : G.Adj u v := hL (u, v) (by simp)
    have hne : u ≠ v := huv.ne
    have hbu : 1 ≤ b u := by
      have := hb u
      simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
      omega
    have hbv : 1 ≤ b v := by
      have := hb v
      simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm] at this
      omega
    let b' : Fin n → ℕ := fun w => if w = u then b u - 1 else if w = v then b v - 1 else b w
    have hb' : ∀ w, ((L'.map (fun p => Finsupp.single p.1 1 + Finsupp.single p.2 1)).sum : Fin n →₀ ℕ) w ≤ b' w := by
      intro w
      have hw := hb w
      simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply] at hw
      by_cases hwu : w = u
      · subst hwu
        dsimp only [b']
        simp only [if_true, if_neg hne.symm] at hw ⊢
        omega
      · by_cases hwv : w = v
        · subst hwv
          dsimp only [b']
          simp only [if_neg hne, if_neg hne.symm, if_true] at hw ⊢
          omega
        · dsimp only [b']
          simp only [if_neg hwu, if_neg hwv, if_neg (Ne.symm hwu), if_neg (Ne.symm hwv)] at hw ⊢
          omega
    obtain ⟨M', hM', hcard'⟩ :=
      hasMatchingSize_of_list G L' b' (fun p hp => hL p (by simp [hp])) hb'
    have hle_b : ∀ w, b' w ≤ b w := by
      intro w
      dsimp only [b']
      by_cases hwu : w = u
      · subst hwu; simp only [if_true]; omega
      · by_cases hwv : w = v
        · subst hwv; simp only [if_neg hne.symm, if_true]; omega
        · simp only [if_neg hwu, if_neg hwv]; exact le_rfl
    let ι : blowupGraph G b' →g blowupGraph G b :=
      { toFun := fun ⟨w, i⟩ => ⟨w, Fin.castLE (hle_b w) i⟩
        map_rel' := by
          rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ h
          exact h }
    have hι_inj : Function.Injective ι := by
      rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ heq
      have hw : w₁ = w₂ := congrArg Sigma.fst heq
      subst hw
      congr 1
      apply Fin.ext
      have := congrArg (fun z : BlowupVert b => z.2.1) heq
      simpa [ι] using this
    let M1 : (blowupGraph G b).Subgraph := M'.map ι
    have hM1 : M1.IsMatching := hM'.map ι hι_inj
    let x : BlowupVert b := ⟨u, ⟨b u - 1, by omega⟩⟩
    let y : BlowupVert b := ⟨v, ⟨b v - 1, by omega⟩⟩
    have hxy : (blowupGraph G b).Adj x y := huv
    let M2 : (blowupGraph G b).Subgraph := (blowupGraph G b).subgraphOfAdj hxy
    have hM2 : M2.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hxy
    have hx_not : x ∉ M1.verts := by
      rintro ⟨⟨w, i⟩, -, heq⟩
      have hw : w = u := congrArg Sigma.fst heq
      subst hw
      have hi := congrArg (fun z : BlowupVert b => z.2.1) heq
      dsimp [ι, x] at hi
      have hlt := i.isLt
      dsimp [b'] at hlt
      simp only [if_true] at hlt
      omega
    have hy_not : y ∉ M1.verts := by
      rintro ⟨⟨w, i⟩, -, heq⟩
      have hw : w = v := congrArg Sigma.fst heq
      subst hw
      have hi := congrArg (fun z : BlowupVert b => z.2.1) heq
      dsimp [ι, y] at hi
      have hlt := i.isLt
      dsimp [b'] at hlt
      simp only [if_neg hne.symm, if_true] at hlt
      omega
    have hdisj : Disjoint M1.support M2.support := by
      rw [hM1.support_eq_verts, hM2.support_eq_verts, SimpleGraph.subgraphOfAdj_verts,
        Set.disjoint_right]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hx_not
      · exact hy_not
    refine ⟨M1 ⊔ M2, hM1.sup hM2 hdisj, ?_⟩
    have hverts : (M1 ⊔ M2).verts = M1.verts ∪ {x, y} := by
      simp [M2, SimpleGraph.subgraphOfAdj_verts]
    have hdisj_v : Disjoint M1.verts ({x, y} : Set (BlowupVert b)) := by
      rw [Set.disjoint_right]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    have hxy_ne : x ≠ y := fun h => hne (congrArg Sigma.fst h)
    have hcard1 : M1.verts.ncard = M'.verts.ncard := by
      simp [M1, Set.ncard_image_of_injective _ hι_inj]
    have hcard2 : ({x, y} : Set (BlowupVert b)).ncard = 2 := by
      rw [Set.ncard_pair hxy_ne]
    rw [hverts, Set.ncard_union_eq hdisj_v, hcard1, hcard', hcard2]
    simp only [List.length_cons]
    omega

private lemma isEdgeSum_of_hasMatchingSize {n : ℕ} (G : SimpleGraph (Fin n))
    (b : Fin n → ℕ) (m : ℕ) (hm : HasMatchingSize (blowupGraph G b) m) :
    ∃ c : Fin n →₀ ℕ, IsEdgeSum G m c ∧ ∀ v, c v ≤ b v := by
  classical
  obtain ⟨M, hM, hcard⟩ := hm
  have hdeg : ∀ (x : M.verts) (inst : Fintype (M.coe.neighborSet x)),
      @SimpleGraph.degree M.verts M.coe x inst = 1 := by
    intro x inst
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨y, hy, hyu⟩ := hM x.2
    refine ⟨⟨y, M.edge_vert hy.symm⟩, hy, fun z hz => Subtype.ext (hyu z.1 hz)⟩
  have h2card : 2 * M.coe.edgeFinset.card = M.verts.ncard := by
    have hsum := M.coe.sum_degrees_eq_twice_card_edges
    have hsum1 : ∑ _x : M.verts, (1 : ℕ) = 2 * M.coe.edgeFinset.card := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun x _ => (hdeg x _).symm
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum1
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hsum1
    exact hsum1.symm
  have hm_le : m ≤ M.coe.edgeFinset.card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le
  let pick (e : Sym2 M.verts) : M.verts × M.verts := Quot.out e
  have hpick_eq (e : Sym2 M.verts) : s((pick e).1, (pick e).2) = e := Quot.out_eq e
  let L : List (Fin n × Fin n) := S.toList.map (fun e => ((pick e).1.1.1, (pick e).2.1.1))
  refine ⟨((L.map (fun p => Finsupp.single p.1 1 + Finsupp.single p.2 1)).sum : Fin n →₀ ℕ),
    ⟨L, ?_, ?_, rfl⟩, ?_⟩
  · simp [L, hS_card]
  · intro p hp
    simp only [L, List.mem_map, Finset.mem_toList] at hp
    obtain ⟨e, heS, rfl⟩ := hp
    have heE : e ∈ M.coe.edgeSet := M.coe.mem_edgeFinset.mp (hS_sub heS)
    rw [← hpick_eq e] at heE
    have hadj : M.Adj (pick e).1.1 (pick e).2.1 := heE
    exact M.adj_sub hadj
  · intro v
    let endpt (p : S × Bool) : BlowupVert b :=
      if p.2 then (pick p.1.1).2.1 else (pick p.1.1).1.1
    have hendpt_inj : Function.Injective endpt := by
      rintro ⟨⟨e₁, he₁⟩, s₁⟩ ⟨⟨e₂, he₂⟩, s₂⟩ heq
      have hM₁ : M.Adj (pick e₁).1.1 (pick e₁).2.1 := by
        have := M.coe.mem_edgeFinset.mp (hS_sub he₁)
        rwa [← hpick_eq e₁] at this
      have hM₂ : M.Adj (pick e₂).1.1 (pick e₂).2.1 := by
        have := M.coe.mem_edgeFinset.mp (hS_sub he₂)
        rwa [← hpick_eq e₂] at this
      by_cases he : e₁ = e₂
      · subst he
        cases s₁ <;> cases s₂ <;> simp only [endpt] at heq
        · rfl
        · exfalso; exact (M.adj_sub hM₁).ne heq
        · exfalso; exact (M.adj_sub hM₁).ne.symm heq
        · rfl
      · exfalso
        have hinc₁ : ∃ o₁ : M.verts, M.coe.Adj (if s₁ then (pick e₁).2 else (pick e₁).1) o₁ ∧
            e₁ = s((if s₁ then (pick e₁).2 else (pick e₁).1), o₁) := by
          cases s₁
          · exact ⟨(pick e₁).2, hM₁, (hpick_eq e₁).symm⟩
          · refine ⟨(pick e₁).1, hM₁.symm, ?_⟩
            rw [if_pos rfl, Sym2.eq_swap, hpick_eq e₁]
        have hinc₂ : ∃ o₂ : M.verts, M.coe.Adj (if s₂ then (pick e₂).2 else (pick e₂).1) o₂ ∧
            e₂ = s((if s₂ then (pick e₂).2 else (pick e₂).1), o₂) := by
          cases s₂
          · exact ⟨(pick e₂).2, hM₂, (hpick_eq e₂).symm⟩
          · refine ⟨(pick e₂).1, hM₂.symm, ?_⟩
            rw [if_pos rfl, Sym2.eq_swap, hpick_eq e₂]
        rcases hinc₁ with ⟨o₁, ho₁, h1⟩
        rcases hinc₂ with ⟨o₂, ho₂, h2⟩
        have ho₁' : M.Adj (endpt (⟨e₁, he₁⟩, s₁)) o₁.1 := by cases s₁ <;> exact ho₁
        have ho₂' : M.Adj (endpt (⟨e₁, he₁⟩, s₁)) o₂.1 := by
          rw [heq]
          cases s₂ <;> exact ho₂
        have ho_eq : o₁ = o₂ := Subtype.ext (hM.eq_of_adj_left ho₁' ho₂')
        have hpt_eq : (if s₁ then (pick e₁).2 else (pick e₁).1) =
            (if s₂ then (pick e₂).2 else (pick e₂).1) :=
          Subtype.ext (by cases s₁ <;> cases s₂ <;> exact heq)
        apply he
        rw [h1, h2, hpt_eq, ho_eq]
    have hsum_eq : ((L.map (fun p => Finsupp.single p.1 1 + Finsupp.single p.2 1)).sum : Fin n →₀ ℕ) v =
        (Finset.univ.filter (fun p : S × Bool => (endpt p).1 = v)).card := by
      have hL_eq : ((L.map (fun p => Finsupp.single p.1 1 + Finsupp.single p.2 1)).sum : Fin n →₀ ℕ) v =
          ∑ e ∈ S, ((if (pick e).1.1.1 = v then 1 else 0) +
            (if (pick e).2.1.1 = v then 1 else 0)) := by
        have hlist : ∀ (xs : List (Sym2 M.verts)),
            (((xs.map (fun e => ((pick e).1.1.1, (pick e).2.1.1))).map
              (fun p => Finsupp.single p.1 1 + Finsupp.single p.2 1)).sum : Fin n →₀ ℕ) v =
            (xs.map (fun e => (if (pick e).1.1.1 = v then 1 else 0) +
              (if (pick e).2.1.1 = v then 1 else 0))).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons e xs ih =>
            simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply, ih]
            congr 1
            simp only [Finsupp.single_apply, eq_comm]
        dsimp only [L]
        rw [hlist, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hL_eq]
      have hprod : (Finset.univ.filter (fun p : S × Bool => (endpt p).1 = v)).card =
          ∑ e : S, ((if (pick e.1).1.1.1 = v then 1 else 0) +
            (if (pick e.1).2.1.1 = v then 1 else 0)) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Fintype.sum_bool, endpt]
        exact add_comm _ _
      rw [hprod]
      exact (Finset.sum_coe_sort S _).symm
    rw [hsum_eq]
    let f : {p : S × Bool // (endpt p).1 = v} → Fin (b v) :=
      fun p => Fin.cast (congrArg b p.2) (endpt p.1).2
    have hf_inj : Function.Injective f := by
      rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
      apply Subtype.ext
      apply hendpt_inj
      apply Sigma.ext (hp₁.trans hp₂.symm)
      have hcast : ∀ {a₁ a₂ b₀ : ℕ} (h₁ : a₁ = b₀) (h₂ : a₂ = b₀) (i₁ : Fin a₁) (i₂ : Fin a₂),
          Fin.cast h₁ i₁ = Fin.cast h₂ i₂ → HEq i₁ i₂ := by
        rintro _ _ _ rfl rfl i₁ i₂ h
        simpa using h
      exact hcast (congrArg b hp₁) (congrArg b hp₂) _ _ heq
    calc (Finset.univ.filter (fun p : S × Bool => (endpt p).1 = v)).card
        = Fintype.card {p : S × Bool // (endpt p).1 = v} := (Fintype.card_subtype _).symm
      _ ≤ Fintype.card (Fin (b v)) := Fintype.card_le_of_injective f hf_inj
      _ = b v := Fintype.card_fin (b v)

private abbrev addUniv {W : Type*} (H : SimpleGraph W) (d : ℕ) :
    SimpleGraph (W ⊕ Fin d) where
  Adj x y := match x, y with
    | .inl u, .inl v => H.Adj u v
    | .inr i, .inr j => i ≠ j
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨fun x y h => by
    rcases x with u | i <;> rcases y with v | j
    · exact H.adj_symm h
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨fun x h => by
    rcases x with u | i
    · exact H.loopless.irrefl u h
    · exact h rfl⟩

private lemma hasMatchingSize_iff_perfect_addUniv {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (k d : ℕ) (hd : 2 * k + d = Fintype.card W) :
    HasMatchingSize H k ↔
      ∃ M : (addUniv H d).Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨M, hM, hMk⟩
    have hM_even : Even M.verts.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      exact hM.even_card
    have hcard_sum : M.verts.ncard + M.vertsᶜ.ncard = Fintype.card W := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    have hr_le : M.vertsᶜ.ncard ≤ d := by omega
    have hdr_even : Even (d - M.vertsᶜ.ncard) := by
      have : d - M.vertsᶜ.ncard = M.verts.ncard - 2 * k := by omega
      rw [this]
      rcases hM_even with ⟨t, ht⟩
      refine ⟨t - k, ?_⟩
      omega
    have ht_le : M.vertsᶜ.ncard ≤ (Set.univ : Set (Fin d)).ncard := by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hr_le
    obtain ⟨t, -, ht_card⟩ := Set.exists_subset_card_eq ht_le
    let emb : H →g addUniv H d := ⟨Sum.inl, fun h => h⟩
    let M1 : (addUniv H d).Subgraph := M.map emb
    have hM1 : M1.IsMatching := hM.map emb Sum.inl_injective
    have heq_card : (Sum.inl '' M.vertsᶜ : Set (W ⊕ Fin d)).ncard =
        (Sum.inr '' (t : Set (Fin d)) : Set (W ⊕ Fin d)).ncard := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective, ht_card]
    obtain ⟨f⟩ : Nonempty ((Sum.inl '' M.vertsᶜ : Set (W ⊕ Fin d)) ≃ (Sum.inr '' t)) := by
      rw [← Cardinal.eq, ← Set.cast_ncard (Set.toFinite _),
        ← Set.cast_ncard (Set.toFinite _), heq_card]
    have hdisj12 : Disjoint (Sum.inl '' M.vertsᶜ : Set (W ⊕ Fin d)) (Sum.inr '' t) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, -, rfl⟩ ⟨i, -, h⟩
      cases h
    obtain ⟨M2, hM2_verts, hM2⟩ := SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
      (G := addUniv H d) hdisj12 f (fun ⟨z, hz⟩ => by
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨y, _, hy⟩ := (f ⟨Sum.inl w, ⟨w, hw, rfl⟩⟩).2
        rw [← hy]
        trivial)
    have hs3_even : Even (Sum.inr '' (Set.univ \ t) : Set (W ⊕ Fin d)).ncard := by
      rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_diff (Set.subset_univ t),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, ht_card]
      exact hdr_even
    have hs3_clique : (addUniv H d).IsClique (Sum.inr '' (Set.univ \ t)) := by
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hij
      exact fun h => hij (congrArg Sum.inr h)
    obtain ⟨M3, hM3_verts, hM3⟩ :=
      (hs3_clique.even_iff_exists_isMatching (Set.toFinite _)).mp hs3_even
    have hdisj_12 : Disjoint M1.support M2.support := by
      rw [hM1.support_eq_verts, hM2.support_eq_verts, hM2_verts, Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ (⟨w', hw', h⟩ | ⟨i, -, h⟩)
      · exact hw' (Sum.inl_injective h ▸ hw)
      · cases h
    have hdisj_13 : Disjoint M1.support M3.support := by
      rw [hM1.support_eq_verts, hM3.support_eq_verts, hM3_verts, Set.disjoint_left]
      rintro _ ⟨w, -, rfl⟩ ⟨i, -, h⟩
      cases h
    have hdisj_23 : Disjoint M2.support M3.support := by
      rw [hM2.support_eq_verts, hM3.support_eq_verts, hM2_verts, hM3_verts, Set.disjoint_left]
      rintro _ (⟨w, -, rfl⟩ | ⟨i, hit, rfl⟩) ⟨j, hj, h⟩
      · cases h
      · exact hj.2 (Sum.inr_injective h ▸ hit)
    have hM12 : (M1 ⊔ M2).IsMatching := hM1.sup hM2 hdisj_12
    have hdisj_12_3 : Disjoint (M1 ⊔ M2).support M3.support := by
      rw [hM12.support_eq_verts, SimpleGraph.Subgraph.verts_sup,
        ← hM1.support_eq_verts, ← hM2.support_eq_verts, Set.disjoint_union_left]
      exact ⟨hdisj_13, hdisj_23⟩
    refine ⟨(M1 ⊔ M2) ⊔ M3, hM12.sup hM3 hdisj_12_3, ?_⟩
    intro z
    rcases z with w | i
    · by_cases hw : w ∈ M.verts
      · left; left; exact ⟨w, hw, rfl⟩
      · left; right; rw [hM2_verts]; left; exact ⟨w, hw, rfl⟩
    · by_cases hi : i ∈ t
      · left; right; rw [hM2_verts]; right; exact ⟨i, hi, rfl⟩
      · right; rw [hM3_verts]; exact ⟨i, ⟨Set.mem_univ i, hi⟩, rfl⟩
  · rintro ⟨M', hM'⟩
    let M : H.Subgraph :=
      { verts := {w : W | ∃ w' : W, M'.Adj (.inl w) (.inl w')}
        Adj := fun w₁ w₂ => M'.Adj (.inl w₁) (.inl w₂)
        adj_sub := fun h => M'.adj_sub h
        edge_vert := fun h => ⟨_, h⟩
        symm := ⟨fun _ _ h => M'.adj_symm h⟩ }
    have hM : M.IsMatching := by
      rintro w ⟨w', hw'⟩
      refine ⟨w', hw', fun z hz => ?_⟩
      exact Sum.inl_injective (hM'.1.eq_of_adj_left (show M'.Adj (.inl w) (.inl z) from hz) hw')
    refine ⟨M, hM, ?_⟩
    have hcompl : ∀ w : (M.vertsᶜ : Set W), ∃ i : Fin d, M'.Adj (.inl w.1) (.inr i) := by
      rintro ⟨w, hw⟩
      obtain ⟨y, hy, -⟩ := hM'.1 (hM'.2 (.inl w))
      rcases y with w' | i
      · exfalso; exact hw ⟨w', hy⟩
      · exact ⟨i, hy⟩
    choose f hf using hcompl
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ heq
      apply Subtype.ext
      apply Sum.inl_injective
      exact hM'.1.eq_of_adj_right (hf w₁) (heq ▸ hf w₂)
    have hle : M.vertsᶜ.ncard ≤ d := by
      calc M.vertsᶜ.ncard
          = Nat.card (M.vertsᶜ : Set W) := (Nat.card_coe_set_eq _).symm
        _ = Fintype.card (M.vertsᶜ : Set W) := Nat.card_eq_fintype_card
        _ ≤ Fintype.card (Fin d) := Fintype.card_le_of_injective f hf_inj
        _ = d := Fintype.card_fin d
    have hsum : M.verts.ncard + M.vertsᶜ.ncard = Fintype.card W := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    omega

private lemma oddComponents_ncard_eq_of_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard := by
  let e : G₁.ConnectedComponent ≃ G₂.ConnectedComponent := φ.connectedComponentEquiv
  have hmem : ∀ c : G₁.ConnectedComponent, c ∈ G₁.oddComponents ↔ e c ∈ G₂.oddComponents := by
    intro c
    have heq : c.supp.ncard = (e c).supp.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp φ c)
    simp [SimpleGraph.oddComponents, heq]
  exact Set.ncard_congr (fun c _ => e c) (fun _ hc => (hmem _).mp hc)
    (fun _ _ _ _ h => e.injective h)
    (fun c' hc' => ⟨e.symm c', (hmem (e.symm c')).mpr (by simpa using hc'), by simp⟩)

private lemma violator_addUniv_subset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (k d : ℕ) (hd : 2 * k + d = Fintype.card W)
    {U : Set (W ⊕ Fin d)}
    (hU : (addUniv H d).IsTutteViolator U) :
    ∀ i : Fin d, Sum.inr i ∈ U := by
  classical
  intro i
  by_contra hi
  let F := ((⊤ : (addUniv H d).Subgraph).deleteVerts U).coe
  let z : ((⊤ : (addUniv H d).Subgraph).deleteVerts U).verts := ⟨Sum.inr i, by simp [hi]⟩
  have hz_adj : ∀ y : ((⊤ : (addUniv H d).Subgraph).deleteVerts U).verts,
      y ≠ z → F.Adj z y := by
    intro y hyz
    have hne : y.1 ≠ Sum.inr i := fun h => hyz (Subtype.ext h)
    rcases y with ⟨w | j, hy⟩
    · exact SimpleGraph.Subgraph.Adj.coe (by
        simp only [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, true_and, SimpleGraph.Subgraph.top_adj] at hy ⊢
        exact ⟨hi, hy.2, trivial⟩)
    · exact SimpleGraph.Subgraph.Adj.coe (by
        simp only [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, true_and, SimpleGraph.Subgraph.top_adj] at hy ⊢
        exact ⟨hi, hy.2, fun h => hne (congrArg Sum.inr h.symm)⟩)
  have hsub : Subsingleton F.ConnectedComponent := by
    constructor
    intro c₁ c₂
    induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | h v₁ =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | h v₂ =>
        have hr (v : ((⊤ : (addUniv H d).Subgraph).deleteVerts U).verts) : F.Reachable z v := by
          by_cases hv : v = z
          · subst hv; exact SimpleGraph.Reachable.refl z
          · exact (hz_adj v hv).reachable
        exact SimpleGraph.ConnectedComponent.eq.mpr ((hr v₁).symm.trans (hr v₂))
  have hoc_le : F.oddComponents.ncard ≤ 1 := by
    have hle := Set.ncard_le_ncard (Set.subset_univ F.oddComponents) (Set.toFinite _)
    have h1 : (Set.univ : Set F.ConnectedComponent).ncard ≤ 1 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    exact le_trans hle h1
  rw [SimpleGraph.IsTutteViolator] at hU
  change U.ncard < F.oddComponents.ncard at hU
  by_cases hU0 : U = ∅
  · subst hU0
    have heven_card : Even (Nat.card ((⊤ : (addUniv H d).Subgraph).deleteVerts ∅).verts) := by
      have hcard : Nat.card ((⊤ : (addUniv H d).Subgraph).deleteVerts ∅).verts =
          Fintype.card W + d := by
        rw [Nat.card_eq_fintype_card]
        have heqv : ((⊤ : (addUniv H d).Subgraph).deleteVerts ∅).verts ≃ (W ⊕ Fin d) :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, by simp⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr heqv, Fintype.card_sum, Fintype.card_fin]
      rw [hcard]
      refine ⟨Fintype.card W - k, ?_⟩
      omega
    have hoc_not_odd : ¬ Odd F.oddComponents.ncard := by
      rw [SimpleGraph.odd_ncard_oddComponents]
      exact Nat.not_odd_iff_even.mpr heven_card
    have hoc0 : F.oddComponents.ncard = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoc_le with h0 | h1
      · exact h0
      · exfalso; exact hoc_not_odd (h1 ▸ odd_one)
    omega
  · have hpos : 1 ≤ U.ncard :=
      (Set.ncard_pos (Set.toFinite U)).mpr (Set.nonempty_iff_ne_empty.mpr hU0)
    omega

private def deleteVerts_addUniv_iso {W : Type*} (H : SimpleGraph W) (d : ℕ)
    (U : Set (W ⊕ Fin d)) (hU_inr : ∀ i : Fin d, Sum.inr i ∈ U) :
    ((⊤ : (addUniv H d).Subgraph).deleteVerts U).coe ≃g
      ((⊤ : H.Subgraph).deleteVerts {x | Sum.inl x ∈ U}).coe :=
  { toFun := fun ⟨z, hz⟩ =>
      match z, hz with
      | .inl x, hx => ⟨x, by simpa using hx⟩
      | .inr i, hi => False.elim (hi.2 (hU_inr i))
    invFun := fun ⟨x, hx⟩ => ⟨.inl x, by simpa using hx⟩
    left_inv := by
      rintro ⟨x | i, hx⟩
      · rfl
      · exact False.elim (hx.2 (hU_inr i))
    right_inv := fun ⟨_, _⟩ => rfl
    map_rel_iff' := by
      rintro ⟨x | i, hx⟩ ⟨y | j, hy⟩
      · have hx' : Sum.inl x ∉ U := hx.2
        have hy' : Sum.inl y ∉ U := hy.2
        change ((⊤ : H.Subgraph).deleteVerts {a | Sum.inl a ∈ U}).coe.Adj
            ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩ ↔
          ((⊤ : (addUniv H d).Subgraph).deleteVerts U).coe.Adj ⟨Sum.inl x, hx⟩ ⟨Sum.inl y, hy⟩
        simp [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj, hx', hy']
      · exact False.elim (hy.2 (hU_inr j))
      · exact False.elim (hx.2 (hU_inr i))
      · exact False.elim (hx.2 (hU_inr i)) }

private lemma deleteVerts_coe_adj {V : Type*} {H : SimpleGraph V} {S : Set V}
    {x y : ((⊤ : H.Subgraph).deleteVerts S).verts} :
    ((⊤ : H.Subgraph).deleteVerts S).coe.Adj x y ↔ H.Adj x.1 y.1 := by
  have hx : x.1 ∉ S := x.2.2
  have hy : y.1 ∉ S := y.2.2
  simp [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj, hx, hy]

private lemma blowupVert_card_add_two {n : ℕ} (b : Fin n → ℕ) (u v : Fin n) (hne : u ≠ v) :
    Fintype.card (BlowupVert (fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0))) =
      Fintype.card (BlowupVert b) + 2 := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  have hsplit : ∀ w : Fin n, b w + (if w = u then 1 else 0) + (if w = v then 1 else 0) =
      b w + ((if w = u then 1 else 0) + (if w = v then 1 else 0)) := fun _ => by omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

private lemma violator_case_edge {n : ℕ} (G : SimpleGraph (Fin n)) (b : Fin n → ℕ)
    (k d : ℕ) (S : Set (BlowupVert b))
    (hF_viol : S.ncard + d < ((⊤ : (blowupGraph G b).Subgraph).deleteVerts S).coe.oddComponents.ncard)
    (c : ((⊤ : (blowupGraph G b).Subgraph).deleteVerts S).coe.ConnectedComponent)
    (hc_mem : c ∈ ((⊤ : (blowupGraph G b).Subgraph).deleteVerts S).coe.oddComponents)
    (hc_ge2 : 2 ≤ c.supp.ncard)
    (hstep : ∀ u v : Fin n, G.Adj u v →
      ∃ M : (addUniv (blowupGraph G (fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0))) d).Subgraph,
        M.IsPerfectMatching) :
    False := by
  classical
  let H := blowupGraph G b
  let F := ((⊤ : H.Subgraph).deleteVerts S).coe
  change S.ncard + d < F.oddComponents.ncard at hF_viol
  have hc_pos : 0 < c.supp.ncard := by rcases hc_mem with ⟨m, hm⟩; omega
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_of_ncard_ne_zero hc_pos.ne'
  have hdiff_ne : (c.supp \ {x₀}).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    rw [Set.ncard_diff_singleton_of_mem hx₀]
    omega)
  obtain ⟨y₀, hy₀_diff⟩ := hdiff_ne
  have hy₀ : y₀ ∈ c.supp := hy₀_diff.1
  have hne_xy : x₀ ≠ y₀ := fun h => hy₀_diff.2 (h.symm ▸ Set.mem_singleton x₀)
  have hreach : F.Reachable x₀ y₀ := by
    rw [← SimpleGraph.ConnectedComponent.eq]
    have hx_c : F.connectedComponentMk x₀ = c := hx₀
    have hy_c : F.connectedComponentMk y₀ = c := hy₀
    rw [hx_c, hy_c]
  obtain ⟨w⟩ := hreach
  obtain ⟨y₁, hy₁_adj⟩ : ∃ y₁ : ((⊤ : H.Subgraph).deleteVerts S).verts, F.Adj x₀ y₁ := by
    cases w with
    | nil => exact (hne_xy rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  let u := x₀.1.1
  let v := y₁.1.1
  have huv : G.Adj u v := deleteVerts_coe_adj.mp hy₁_adj
  have hne_uv : u ≠ v := huv.ne
  let b' : Fin n → ℕ := fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0)
  let H' := blowupGraph G b'
  obtain ⟨M', hM'⟩ := hstep u v huv
  let ι : BlowupVert b → BlowupVert b' := fun ⟨w, i⟩ =>
    ⟨w, ⟨i.1, by dsimp only [b']; have := i.isLt; omega⟩⟩
  have hι_inj : Function.Injective ι := by
    rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ heq
    have hw : w₁ = w₂ := congrArg Sigma.fst heq
    subst hw
    congr 1
    apply Fin.ext
    have := congrArg (fun z : BlowupVert b' => z.2.1) heq
    simpa [ι] using this
  let uStar : BlowupVert b' := ⟨u, ⟨b u, by dsimp only [b']; simp [hne_uv]⟩⟩
  let vStar : BlowupVert b' := ⟨v, ⟨b v, by dsimp only [b']; simp [hne_uv.symm]⟩⟩
  have hι_ne_u : ∀ x : BlowupVert b, ι x ≠ uStar := by
    rintro ⟨w, i⟩ heq
    have hw : w = u := congrArg Sigma.fst heq
    subst hw
    have hi := congrArg (fun z : BlowupVert b' => z.2.1) heq
    dsimp [ι, uStar] at hi
    omega
  have hι_ne_v : ∀ x : BlowupVert b, ι x ≠ vStar := by
    rintro ⟨w, i⟩ heq
    have hw : w = v := congrArg Sigma.fst heq
    subst hw
    have hi := congrArg (fun z : BlowupVert b' => z.2.1) heq
    dsimp [ι, vStar] at hi
    omega
  have huv_star_ne : uStar ≠ vStar :=
    fun heq => hne_uv (congrArg (Sigma.fst : BlowupVert b' → Fin n) heq)
  let S' : Set (BlowupVert b') := ι '' S
  let F' := ((⊤ : H'.Subgraph).deleteVerts S').coe
  have hu_nmem : uStar ∉ S' := by
    rintro ⟨x, -, hx⟩
    exact hι_ne_u x hx
  have hv_nmem : vStar ∉ S' := by
    rintro ⟨x, -, hx⟩
    exact hι_ne_v x hx
  let uStar' : ((⊤ : H'.Subgraph).deleteVerts S').verts := ⟨uStar, Set.mem_univ _, hu_nmem⟩
  let vStar' : ((⊤ : H'.Subgraph).deleteVerts S').verts := ⟨vStar, Set.mem_univ _, hv_nmem⟩
  let ιF : F →g F' :=
    { toFun := fun ⟨x, hx⟩ => ⟨ι x, by
        simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, true_and] at hx ⊢
        rintro ⟨x', hx', heq⟩
        exact hx (hι_inj heq ▸ hx')⟩
      map_rel' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ h
        exact deleteVerts_coe_adj.mpr (show H'.Adj (ι x) (ι y) from deleteVerts_coe_adj.mp h) }
  have hιF_inj : Function.Injective ιF := fun x y h =>
    Subtype.ext (hι_inj (congrArg Subtype.val h))
  have hback : ∀ z : ((⊤ : H'.Subgraph).deleteVerts S').verts,
      z ≠ uStar' → z ≠ vStar' → ∃ x : ((⊤ : H.Subgraph).deleteVerts S).verts, ιF x = z := by
    rintro ⟨⟨w, i⟩, hz⟩ hnu hnv
    have hlt : i.1 < b w := by
      by_cases hwu : w = u
      · subst hwu
        have hlt' := i.isLt
        dsimp only [b'] at hlt'
        simp only [if_true, if_neg hne_uv] at hlt'
        have hne_i : i.1 ≠ b u := by
          intro hi
          apply hnu
          dsimp only [uStar', uStar]
          exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
        omega
      · by_cases hwv : w = v
        · subst hwv
          have hlt' := i.isLt
          dsimp only [b'] at hlt'
          simp only [if_neg hwu, if_true] at hlt'
          have hne_i : i.1 ≠ b v := by
            intro hi
            apply hnv
            dsimp only [vStar', vStar]
            exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
          omega
        · have hlt' := i.isLt
          dsimp only [b'] at hlt'
          simp only [if_neg hwu, if_neg hwv] at hlt'
          omega
    let x₀' : BlowupVert b := ⟨w, ⟨i.1, hlt⟩⟩
    have hx₀'_mem : x₀' ∈ ((⊤ : H.Subgraph).deleteVerts S).verts := by
      simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
        Set.mem_sdiff, Set.mem_univ, true_and] at hz ⊢
      intro hxS
      apply hz
      exact ⟨x₀', hxS, by simp [ι, x₀']⟩
    exact ⟨⟨x₀', hx₀'_mem⟩, Subtype.ext (by simp [ιF, ι, x₀'])⟩
  let π_fun (z : ((⊤ : H'.Subgraph).deleteVerts S').verts) :
      ((⊤ : H.Subgraph).deleteVerts S).verts :=
    if h1 : z = uStar' then x₀
    else if h2 : z = vStar' then y₁
    else (hback z h1 h2).choose
  have hπ_ι (x : ((⊤ : H.Subgraph).deleteVerts S).verts) : π_fun (ιF x) = x := by
    have h1 : ιF x ≠ uStar' := fun h => hι_ne_u x.1 (congrArg Subtype.val h)
    have h2 : ιF x ≠ vStar' := fun h => hι_ne_v x.1 (congrArg Subtype.val h)
    dsimp only [π_fun]
    rw [dif_neg h1, dif_neg h2]
    exact hιF_inj (hback (ιF x) h1 h2).choose_spec
  have hπ_u : π_fun uStar' = x₀ := dif_pos rfl
  have hπ_v : π_fun vStar' = y₁ := by
    have hne' : vStar' ≠ uStar' := fun h => huv_star_ne (congrArg Subtype.val h).symm
    dsimp only [π_fun]
    rw [dif_neg hne', dif_pos rfl]
  have hπ_fst (z : ((⊤ : H'.Subgraph).deleteVerts S').verts) : (π_fun z).1.1 = z.1.1 := by
    by_cases h1 : z = uStar'
    · rw [h1, hπ_u]
    · by_cases h2 : z = vStar'
      · rw [h2, hπ_v]
      · dsimp only [π_fun]
        rw [dif_neg h1, dif_neg h2]
        have hch := (hback z h1 h2).choose_spec
        have := congrArg (fun a : ((⊤ : H'.Subgraph).deleteVerts S').verts => a.1.1) hch
        simpa [ιF, ι] using this
  let πF : F' →g F :=
    { toFun := π_fun
      map_rel' := by
        intro a b_v hab
        have hab' : G.Adj a.1.1 b_v.1.1 := deleteVerts_coe_adj.mp hab
        apply deleteVerts_coe_adj.mpr
        change G.Adj (π_fun a).1.1 (π_fun b_v).1.1
        rw [hπ_fst a, hπ_fst b_v]
        exact hab' }
  let φ : F.ConnectedComponent → F'.ConnectedComponent := SimpleGraph.ConnectedComponent.map ιF
  have hφ_left : Function.LeftInverse (SimpleGraph.ConnectedComponent.map πF) φ := by
    intro d₀
    dsimp only [φ]
    rw [SimpleGraph.ConnectedComponent.map_comp]
    have hcomp : πF.comp ιF = SimpleGraph.Hom.id := DFunLike.ext _ _ hπ_ι
    rw [hcomp, SimpleGraph.ConnectedComponent.map_id]
  have hφ_inj : Function.Injective φ := hφ_left.injective
  have hu_in_c : F'.connectedComponentMk uStar' = φ c := by
    have h1 : F'.Adj uStar' vStar' := deleteVerts_coe_adj.mpr huv
    have h2 : F'.Adj vStar' (ιF x₀) := deleteVerts_coe_adj.mpr huv.symm
    have hr : F'.Reachable uStar' (ιF x₀) := h1.reachable.trans h2.reachable
    have hx_c : F.connectedComponentMk x₀ = c := hx₀
    dsimp only [φ]
    rw [← hx_c, SimpleGraph.ConnectedComponent.map_mk]
    exact SimpleGraph.ConnectedComponent.eq.mpr hr
  have hv_in_c : F'.connectedComponentMk vStar' = φ c := by
    have h2 : F'.Adj vStar' (ιF x₀) := deleteVerts_coe_adj.mpr huv.symm
    have hx_c : F.connectedComponentMk x₀ = c := hx₀
    dsimp only [φ]
    rw [← hx_c, SimpleGraph.ConnectedComponent.map_mk]
    exact SimpleGraph.ConnectedComponent.eq.mpr h2.reachable
  have hφ_mem : ∀ d₀ ∈ F.oddComponents, φ d₀ ∈ F'.oddComponents := by
    intro d₀ hd₀
    by_cases hdc : d₀ = c
    · subst hdc
      have hsupp : (φ d₀).supp = (ιF '' d₀.supp) ∪ {uStar', vStar'} := by
        ext z
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_union, Set.mem_image,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hz
          by_cases h1 : z = uStar'
          · right; left; exact h1
          · by_cases h2 : z = vStar'
            · right; right; exact h2
            · obtain ⟨x, rfl⟩ := hback z h1 h2
              left
              refine ⟨x, ?_, rfl⟩
              have := congrArg (SimpleGraph.ConnectedComponent.map πF) hz
              change SimpleGraph.ConnectedComponent.map πF (F'.connectedComponentMk (ιF x)) =
                SimpleGraph.ConnectedComponent.map πF (φ d₀) at this
              rw [SimpleGraph.ConnectedComponent.map_mk, hφ_left d₀] at this
              change F.connectedComponentMk (π_fun (ιF x)) = d₀ at this
              rwa [hπ_ι] at this
        · rintro (⟨x, hx, rfl⟩ | rfl | rfl)
          · have hx' : F.connectedComponentMk x = d₀ := hx
            rw [← hx']
            rfl
          · exact hu_in_c
          · exact hv_in_c
      have hdisj : Disjoint (ιF '' d₀.supp) {uStar', vStar'} := by
        rw [Set.disjoint_right]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rintro ⟨x, -, hx⟩
        rcases hz with rfl | rfl
        · exact hι_ne_u x.1 (congrArg Subtype.val hx)
        · exact hι_ne_v x.1 (congrArg Subtype.val hx)
      have hnc : (φ d₀).supp.ncard = d₀.supp.ncard + 2 := by
        rw [hsupp, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hιF_inj,
          Set.ncard_pair (fun h => huv_star_ne (congrArg Subtype.val h))]
      show Odd (φ d₀).supp.ncard
      rw [hnc]
      exact hd₀.add_even even_two
    · have hsupp : (φ d₀).supp = ιF '' d₀.supp := by
        ext z
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
        constructor
        · intro hz
          have h1 : z ≠ uStar' := by
            rintro rfl
            exact hdc (hφ_inj (hu_in_c.symm.trans hz)).symm
          have h2 : z ≠ vStar' := by
            rintro rfl
            exact hdc (hφ_inj (hv_in_c.symm.trans hz)).symm
          obtain ⟨x, rfl⟩ := hback z h1 h2
          refine ⟨x, ?_, rfl⟩
          have := congrArg (SimpleGraph.ConnectedComponent.map πF) hz
          change SimpleGraph.ConnectedComponent.map πF (F'.connectedComponentMk (ιF x)) =
            SimpleGraph.ConnectedComponent.map πF (φ d₀) at this
          rw [SimpleGraph.ConnectedComponent.map_mk, hφ_left d₀] at this
          change F.connectedComponentMk (π_fun (ιF x)) = d₀ at this
          rwa [hπ_ι] at this
        · rintro ⟨x, hx, rfl⟩
          have hx' : F.connectedComponentMk x = d₀ := hx
          rw [← hx']
          rfl
      show Odd (φ d₀).supp.ncard
      rw [hsupp, Set.ncard_image_of_injective _ hιF_inj]
      exact hd₀
  have hF'_card : F.oddComponents.ncard ≤ F'.oddComponents.ncard :=
    Set.ncard_le_ncard_of_injOn φ hφ_mem (fun _ _ _ _ h => hφ_inj h) (Set.toFinite _)
  let U' : Set (BlowupVert b' ⊕ Fin d) := (Sum.inl '' S') ∪ (Sum.inr '' Set.univ)
  have hU'_card : U'.ncard = S.ncard + d := by
    have hdisj : Disjoint (Sum.inl '' S' : Set (BlowupVert b' ⊕ Fin d)) (Sum.inr '' Set.univ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h'⟩
      cases h'
    rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_image_of_injective _ hι_inj,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hS'_eq : {x | Sum.inl x ∈ U'} = S' := by
    ext x
    simp [U']
  have hU'_inr : ∀ i : Fin d, Sum.inr i ∈ U' := fun i => Or.inr ⟨i, Set.mem_univ i, rfl⟩
  let hiso_eq : ((⊤ : H'.Subgraph).deleteVerts {x | Sum.inl x ∈ U'}).coe ≃g F' :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, by simpa [hS'_eq] using hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, by simpa [hS'_eq] using hx⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        have hx₁ : x ∉ ({a | Sum.inl a ∈ U'} : Set _) := hx.2
        have hy₁ : y ∉ ({a | Sum.inl a ∈ U'} : Set _) := hy.2
        have hx₂ : x ∉ S' := hS'_eq ▸ hx₁
        have hy₂ : y ∉ S' := hS'_eq ▸ hy₁
        change F'.Adj ⟨x, by simpa [hS'_eq] using hx⟩ ⟨y, by simpa [hS'_eq] using hy⟩ ↔
          ((⊤ : H'.Subgraph).deleteVerts {a | Sum.inl a ∈ U'}).coe.Adj ⟨x, hx⟩ ⟨y, hy⟩
        simp [F', SimpleGraph.Subgraph.coe_adj, hx₁, hy₁, hx₂, hy₂] }
  have hiso' := (deleteVerts_addUniv_iso H' d U' hU'_inr).trans hiso_eq
  have hoc_eq : ((⊤ : (addUniv H' d).Subgraph).deleteVerts U').coe.oddComponents.ncard =
      F'.oddComponents.ncard := oddComponents_ncard_eq_of_iso hiso'
  have hviol' : (addUniv H' d).IsTutteViolator U' := by
    rw [SimpleGraph.IsTutteViolator, hoc_eq, hU'_card]
    omega
  exact SimpleGraph.not_isTutteViolator_of_isPerfectMatching hM' U' hviol'

private lemma violator_case_isol {n : ℕ} (G : SimpleGraph (Fin n)) (b : Fin n → ℕ)
    (hb_active : ∀ v : Fin n, 0 < b v → ∃ w : Fin n, G.Adj v w)
    (k d : ℕ) (S : Set (BlowupVert b))
    (hF_viol : S.ncard + d < ((⊤ : (blowupGraph G b).Subgraph).deleteVerts S).coe.oddComponents.ncard)
    (c₀ : ((⊤ : (blowupGraph G b).Subgraph).deleteVerts S).coe.ConnectedComponent)
    (hc₀_mem : c₀ ∈ ((⊤ : (blowupGraph G b).Subgraph).deleteVerts S).coe.oddComponents)
    (hc₀_le1 : c₀.supp.ncard ≤ 1)
    (hstep : ∀ u v : Fin n, G.Adj u v →
      ∃ M : (addUniv (blowupGraph G (fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0))) d).Subgraph,
        M.IsPerfectMatching) :
    False := by
  classical
  let H := blowupGraph G b
  let F := ((⊤ : H.Subgraph).deleteVerts S).coe
  change S.ncard + d < F.oddComponents.ncard at hF_viol
  have hc₀_pos : 1 ≤ c₀.supp.ncard := by
    rcases hc₀_mem with ⟨m, hm⟩
    omega
  have hc₀_eq1 : c₀.supp.ncard = 1 := by omega
  obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp hc₀_eq1
  have hx₀_mem : x₀ ∈ c₀.supp := by rw [hx₀]; rfl
  let u := x₀.1.1
  have hbu_pos : 0 < b u := x₀.1.2.pos
  obtain ⟨v, huv⟩ := hb_active u hbu_pos
  have hne_uv : u ≠ v := huv.ne
  let b' : Fin n → ℕ := fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0)
  let H' := blowupGraph G b'
  obtain ⟨M', hM'⟩ := hstep u v huv
  let ι : BlowupVert b → BlowupVert b' := fun ⟨w, i⟩ =>
    ⟨w, ⟨i.1, by dsimp only [b']; have := i.isLt; omega⟩⟩
  have hι_inj : Function.Injective ι := by
    rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ heq
    have hw : w₁ = w₂ := congrArg Sigma.fst heq
    subst hw
    congr 1
    apply Fin.ext
    have := congrArg (fun z : BlowupVert b' => z.2.1) heq
    simpa [ι] using this
  let uStar : BlowupVert b' := ⟨u, ⟨b u, by dsimp only [b']; simp [hne_uv]⟩⟩
  let vStar : BlowupVert b' := ⟨v, ⟨b v, by dsimp only [b']; simp [hne_uv.symm]⟩⟩
  have hι_ne_u : ∀ x : BlowupVert b, ι x ≠ uStar := by
    rintro ⟨w, i⟩ heq
    have hw : w = u := congrArg Sigma.fst heq
    subst hw
    have hi := congrArg (fun z : BlowupVert b' => z.2.1) heq
    dsimp [ι, uStar] at hi
    omega
  have hι_ne_v : ∀ x : BlowupVert b, ι x ≠ vStar := by
    rintro ⟨w, i⟩ heq
    have hw : w = v := congrArg Sigma.fst heq
    subst hw
    have hi := congrArg (fun z : BlowupVert b' => z.2.1) heq
    dsimp [ι, vStar] at hi
    omega
  have huv_star_ne : uStar ≠ vStar := fun heq => hne_uv (congrArg Sigma.fst heq)
  let S' : Set (BlowupVert b') := insert vStar (ι '' S)
  have hv_not_im : vStar ∉ ι '' S := by
    rintro ⟨x, -, hx⟩
    exact hι_ne_v x hx
  have hS'_card : S'.ncard = S.ncard + 1 := by
    rw [Set.ncard_insert_of_notMem hv_not_im (Set.toFinite _),
      Set.ncard_image_of_injective _ hι_inj]
  let F' := ((⊤ : H'.Subgraph).deleteVerts S').coe
  have hu_nmem : uStar ∉ S' := by
    simp only [S', Set.mem_insert_iff, Set.mem_image, not_or]
    refine ⟨huv_star_ne, ?_⟩
    rintro ⟨x, -, hx⟩
    exact hι_ne_u x hx
  let uStar' : ((⊤ : H'.Subgraph).deleteVerts S').verts := ⟨uStar, Set.mem_univ _, hu_nmem⟩
  let ιF : F →g F' :=
    { toFun := fun ⟨x, hx⟩ => ⟨ι x, by
        simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, true_and] at hx ⊢
        simp only [S', Set.mem_insert_iff, Set.mem_image, not_or]
        refine ⟨hι_ne_v x, ?_⟩
        rintro ⟨x', hx', heq⟩
        exact hx (hι_inj heq ▸ hx')⟩
      map_rel' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ h
        exact deleteVerts_coe_adj.mpr (show H'.Adj (ι x) (ι y) from deleteVerts_coe_adj.mp h) }
  have hιF_inj : Function.Injective ιF := fun x y h =>
    Subtype.ext (hι_inj (congrArg Subtype.val h))
  have hback : ∀ z : ((⊤ : H'.Subgraph).deleteVerts S').verts,
      z ≠ uStar' → ∃ x : ((⊤ : H.Subgraph).deleteVerts S).verts, ιF x = z := by
    rintro ⟨⟨w, i⟩, hz⟩ hnu
    have hnv : (⟨w, i⟩ : BlowupVert b') ≠ vStar := by
      intro h
      apply hz.2
      simp [S', h]
    have hlt : i.1 < b w := by
      by_cases hwu : w = u
      · subst hwu
        have hlt' := i.isLt
        dsimp only [b'] at hlt'
        simp only [if_true, if_neg hne_uv] at hlt'
        have hne_i : i.1 ≠ b u := by
          intro hi
          apply hnu
          dsimp only [uStar', uStar]
          exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
        omega
      · by_cases hwv : w = v
        · subst w
          have hlt' := i.isLt
          dsimp only [b'] at hlt'
          simp only [if_neg hwu, if_true] at hlt'
          have hne_i : i.1 ≠ b v := by
            intro hi
            apply hnv
            dsimp only [vStar]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
          omega
        · have hlt' := i.isLt
          dsimp only [b'] at hlt'
          simp only [if_neg hwu, if_neg hwv] at hlt'
          omega
    let x₀' : BlowupVert b := ⟨w, ⟨i.1, hlt⟩⟩
    have hx₀'_mem : x₀' ∈ ((⊤ : H.Subgraph).deleteVerts S).verts := by
      simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
        Set.mem_sdiff, Set.mem_univ, true_and] at hz ⊢
      intro hxS
      apply hz
      exact Set.mem_insert_of_mem _ ⟨x₀', hxS, by simp [ι, x₀']⟩
    exact ⟨⟨x₀', hx₀'_mem⟩, Subtype.ext (by simp [ιF, ι, x₀'])⟩
  have hu_isol : ∀ z : ((⊤ : H'.Subgraph).deleteVerts S').verts, ¬ F'.Adj uStar' z := by
    intro z hadj
    have hne : z ≠ uStar' := hadj.ne.symm
    obtain ⟨x, rfl⟩ := hback z hne
    have hadj_g : H'.Adj uStar'.1 (ιF x).1 := deleteVerts_coe_adj.mp hadj
    have hadj_x₀ : F.Adj x₀ x :=
      deleteVerts_coe_adj.mpr (show H.Adj x₀.1 x.1 from hadj_g)
    have hx_mem : x ∈ c₀.supp := by
      have hx₀_c : F.connectedComponentMk x₀ = c₀ := hx₀_mem
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hx₀_c, SimpleGraph.ConnectedComponent.eq]
      exact hadj_x₀.symm.reachable
    rw [hx₀, Set.mem_singleton_iff] at hx_mem
    subst hx_mem
    exact G.ne_of_adj (show G.Adj u u from hadj_g) rfl
  have hwalk_stay : ∀ {a : ((⊤ : H'.Subgraph).deleteVerts S').verts}
      (x : ((⊤ : H.Subgraph).deleteVerts S).verts), ιF x = a →
      ∀ {z : ((⊤ : H'.Subgraph).deleteVerts S').verts},
        F'.Walk a z → ∃ y : ((⊤ : H.Subgraph).deleteVerts S).verts, ιF y = z ∧ F.Reachable x y := by
    intro a x hx z w
    induction w generalizing x with
    | nil => exact ⟨x, hx, SimpleGraph.Reachable.refl x⟩
    | @cons a b_v c hab hbc ih =>
      subst hx
      have hb_ne : b_v ≠ uStar' := by
        intro hb
        subst hb
        exact hu_isol (ιF x) hab.symm
      obtain ⟨x', hx'⟩ := hback b_v hb_ne
      have hab_g : H'.Adj (ιF x).1 (ιF x').1 := by
        rw [← hx'] at hab
        exact deleteVerts_coe_adj.mp hab
      have hadj : F.Adj x x' :=
        deleteVerts_coe_adj.mpr (show H.Adj x.1 x'.1 from hab_g)
      obtain ⟨y, hy, hxy⟩ := ih x' hx'
      exact ⟨y, hy, hadj.reachable.trans hxy⟩
  have hreach_iff : ∀ x y : ((⊤ : H.Subgraph).deleteVerts S).verts,
      F'.Reachable (ιF x) (ιF y) ↔ F.Reachable x y := by
    intro x y
    constructor
    · rintro ⟨w⟩
      obtain ⟨y', hy', hxy⟩ := hwalk_stay x rfl w
      have : y' = y := hιF_inj hy'
      subst this
      exact hxy
    · intro h
      exact h.map ιF
  have hu_supp : (F'.connectedComponentMk uStar').supp = {uStar'} := by
    ext z
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro h
      obtain ⟨w⟩ := h.symm
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim (hu_isol _ hadj)
    · rintro rfl; exact SimpleGraph.Reachable.refl uStar'
  have hu_odd : F'.connectedComponentMk uStar' ∈ F'.oddComponents := by
    show Odd (F'.connectedComponentMk uStar').supp.ncard
    rw [hu_supp, Set.ncard_singleton]
    exact odd_one
  let φ : F.ConnectedComponent → F'.ConnectedComponent := SimpleGraph.ConnectedComponent.map ιF
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hcc
    induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | h x₁ =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | h x₂ =>
        simp only [φ, SimpleGraph.ConnectedComponent.map_mk,
          SimpleGraph.ConnectedComponent.eq] at hcc ⊢
        exact (hreach_iff x₁ x₂).mp hcc
  have hφ_mem : ∀ c ∈ F.oddComponents, φ c ∈ F'.oddComponents := by
    intro c hc
    have hc_pos : 0 < c.supp.ncard := by rcases hc with ⟨m, hm⟩; omega
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hc_pos.ne'
    have hx_c : F.connectedComponentMk x = c := hx
    have hsupp : (φ c).supp = ιF '' c.supp := by
      ext z
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
      constructor
      · intro hz
        have hrz : F'.Reachable (ιF x) z := by
          rw [← SimpleGraph.ConnectedComponent.eq, hz, ← hx_c]
          rfl
        obtain ⟨w⟩ := hrz
        obtain ⟨y, hy, hxy⟩ := hwalk_stay x rfl w
        refine ⟨y, ?_, hy⟩
        have : F.connectedComponentMk y = c := by
          rw [← hx_c, SimpleGraph.ConnectedComponent.eq]
          exact hxy.symm
        exact this
      · rintro ⟨y, hy, rfl⟩
        have hy' : F.connectedComponentMk y = c := hy
        rw [← hy']
        rfl
    show Odd (φ c).supp.ncard
    rw [hsupp, Set.ncard_image_of_injective _ hιF_inj]
    exact hc
  have hu_nmem : F'.connectedComponentMk uStar' ∉ φ '' F.oddComponents := by
    rintro ⟨c, hc, hceq⟩
    have hc_pos : 0 < c.supp.ncard := by rcases hc with ⟨m, hm⟩; omega
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hc_pos.ne'
    have hx_c : F.connectedComponentMk x = c := hx
    have hrz : F'.Reachable (ιF x) uStar' := by
      dsimp only [φ] at hceq
      rw [← hx_c, SimpleGraph.ConnectedComponent.map_mk] at hceq
      exact SimpleGraph.ConnectedComponent.eq.mp hceq
    obtain ⟨w⟩ := hrz
    obtain ⟨y, hy, -⟩ := hwalk_stay x rfl w
    exact hι_ne_u y.1 (congrArg Subtype.val hy)
  have hsub_ins : insert (F'.connectedComponentMk uStar') (φ '' F.oddComponents) ⊆
      F'.oddComponents := by
    intro c hc
    rcases Set.mem_insert_iff.mp hc with rfl | ⟨c₁, hc₁, rfl⟩
    · exact hu_odd
    · exact hφ_mem c₁ hc₁
  have hF'_card : F.oddComponents.ncard + 1 ≤ F'.oddComponents.ncard := by
    have hle := Set.ncard_le_ncard hsub_ins (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hu_nmem (Set.toFinite _),
      Set.ncard_image_of_injective _ hφ_inj] at hle
    exact hle
  let U' : Set (BlowupVert b' ⊕ Fin d) := (Sum.inl '' S') ∪ (Sum.inr '' Set.univ)
  have hU'_card : U'.ncard = S.ncard + 1 + d := by
    have hdisj : Disjoint (Sum.inl '' S' : Set (BlowupVert b' ⊕ Fin d)) (Sum.inr '' Set.univ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h'⟩
      cases h'
    rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, hS'_card,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hS'_eq : {x | Sum.inl x ∈ U'} = S' := by
    ext x
    simp [U']
  have hU'_inr : ∀ i : Fin d, Sum.inr i ∈ U' := fun i => Or.inr ⟨i, Set.mem_univ i, rfl⟩
  let hiso_eq : ((⊤ : H'.Subgraph).deleteVerts {x | Sum.inl x ∈ U'}).coe ≃g F' :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, by simpa [hS'_eq] using hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, by simpa [hS'_eq] using hx⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        have hx₁ : x ∉ ({a | Sum.inl a ∈ U'} : Set _) := hx.2
        have hy₁ : y ∉ ({a | Sum.inl a ∈ U'} : Set _) := hy.2
        have hx₂ : x ∉ S' := hS'_eq ▸ hx₁
        have hy₂ : y ∉ S' := hS'_eq ▸ hy₁
        change F'.Adj ⟨x, by simpa [hS'_eq] using hx⟩ ⟨y, by simpa [hS'_eq] using hy⟩ ↔
          ((⊤ : H'.Subgraph).deleteVerts {a | Sum.inl a ∈ U'}).coe.Adj ⟨x, hx⟩ ⟨y, hy⟩
        simp [F', SimpleGraph.Subgraph.coe_adj, hx₁, hy₁, hx₂, hy₂] }
  have hiso' := (deleteVerts_addUniv_iso H' d U' hU'_inr).trans hiso_eq
  have hoc_eq : ((⊤ : (addUniv H' d).Subgraph).deleteVerts U').coe.oddComponents.ncard =
      F'.oddComponents.ncard := oddComponents_ncard_eq_of_iso hiso'
  have hviol' : (addUniv H' d).IsTutteViolator U' := by
    rw [SimpleGraph.IsTutteViolator, hoc_eq, hU'_card]
    omega
  exact SimpleGraph.not_isTutteViolator_of_isPerfectMatching hM' U' hviol'

private lemma isEdgeSum_of_add_edge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G ≠ ⊥)
    (k : ℕ) (_hk : 1 ≤ k) (b₀ : Fin n →₀ ℕ)
    (h : ∀ u v : Fin n, G.Adj u v →
      ∃ c : Fin n →₀ ℕ, IsEdgeSum G (k + 1) c ∧ c ≤ b₀ + (Finsupp.single u 1 + Finsupp.single v 1)) :
    ∃ c : Fin n →₀ ℕ, IsEdgeSum G k c ∧ c ≤ b₀ := by
  classical
  let b : Fin n → ℕ := fun v => if ∃ w : Fin n, G.Adj v w then b₀ v else 0
  have hb_active : ∀ v, 0 < b v → ∃ w : Fin n, G.Adj v w := by
    intro v hv
    dsimp only [b] at hv
    split_ifs at hv with hw
    · exact hw
    · omega
  have hb_step : ∀ u v : Fin n, G.Adj u v →
      HasMatchingSize (blowupGraph G (fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0))) (k + 1) := by
    intro u v huv
    obtain ⟨c, ⟨L, hlen, hL, hsum⟩, hle⟩ := h u v huv
    obtain ⟨M, hM, hMcard⟩ := hasMatchingSize_of_list G L
      (fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0)) hL (by
      intro w
      have hcw : c w ≤ b₀ w + ((Finsupp.single u 1 + Finsupp.single v 1 : Fin n →₀ ℕ) w) := hle w
      rw [← hsum] at hcw
      by_cases hact : ∃ z : Fin n, G.Adj w z
      · have hbw : b w = b₀ w := if_pos hact
        rw [hbw]
        have hs : ((Finsupp.single u 1 + Finsupp.single v 1 : Fin n →₀ ℕ) w) =
            (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
          simp [Finsupp.single_apply, eq_comm]
        rw [hs, ← add_assoc] at hcw
        exact hcw
      · have hc0 : ((L.map (fun p => Finsupp.single p.1 1 + Finsupp.single p.2 1)).sum : Fin n →₀ ℕ) w = 0 := by
          clear hcw hle hsum hlen
          induction L with
          | nil => simp
          | cons p L' ih =>
            have hp := hL p (by simp)
            have hne1 : p.1 ≠ w := fun h => hact ⟨p.2, h ▸ hp⟩
            have hne2 : p.2 ≠ w := fun h => hact ⟨p.1, h ▸ hp.symm⟩
            simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply,
              Finsupp.single_apply, if_neg hne1, if_neg hne2]
            simpa using ih (fun q hq => hL q (by simp [hq]))
        rw [hc0]
        exact Nat.zero_le _)
    exact ⟨M, hM, by omega⟩
  have hN_ge : 2 * k ≤ Fintype.card (BlowupVert b) := by
    have hGne : ∃ u v : Fin n, G.Adj u v := by
      by_contra hbot
      push Not at hbot
      apply hG
      ext u v
      simp [hbot u v]
    obtain ⟨u, v, huv⟩ := hGne
    obtain ⟨M, hM, hMk⟩ := hb_step u v huv
    have hle_tot : M.verts.ncard ≤
        Fintype.card (BlowupVert (fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0))) := by
      rw [Set.ncard_eq_toFinset_card']
      exact Finset.card_le_univ _
    have hcard_uv := blowupVert_card_add_two b u v huv.ne
    omega
  set N := Fintype.card (BlowupVert b)
  set d := N - 2 * k
  have hd : 2 * k + d = Fintype.card (BlowupVert b) := by omega
  suffices hmatch : HasMatchingSize (blowupGraph G b) k by
    obtain ⟨c, hc, hcb⟩ := isEdgeSum_of_hasMatchingSize G b k hmatch
    refine ⟨c, hc, fun w => le_trans (hcb w) ?_⟩
    dsimp only [b]
    split_ifs <;> omega
  by_contra hno
  rw [hasMatchingSize_iff_perfect_addUniv (blowupGraph G b) k d hd,
    SimpleGraph.tutte] at hno
  push Not at hno
  obtain ⟨U, hU⟩ := hno
  have hU_inr := violator_addUniv_subset (blowupGraph G b) k d hd hU
  let S : Set (BlowupVert b) := {x | Sum.inl x ∈ U}
  let H := blowupGraph G b
  let F := ((⊤ : H.Subgraph).deleteVerts S).coe
  have hU_eq : U = (Sum.inl '' S) ∪ (Sum.inr '' Set.univ) := by
    ext z
    rcases z with x | i
    · simp [S]
    · simp [hU_inr i]
  have hU_card : U.ncard = S.ncard + d := by
    rw [hU_eq, Set.ncard_union_eq]
    · rw [Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h'⟩
      cases h'
  have hiso := deleteVerts_addUniv_iso H d U hU_inr
  have hF_viol : S.ncard + d < F.oddComponents.ncard := by
    rw [← hU_card, ← oddComponents_ncard_eq_of_iso hiso]
    exact hU
  have hstep' : ∀ u v : Fin n, G.Adj u v →
      ∃ M : (addUniv (blowupGraph G (fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0))) d).Subgraph,
        M.IsPerfectMatching := by
    intro u v huv
    have hd' : 2 * (k + 1) + d =
        Fintype.card (BlowupVert (fun w => b w + (if w = u then 1 else 0) + (if w = v then 1 else 0))) := by
      rw [blowupVert_card_add_two b u v huv.ne]
      omega
    exact (hasMatchingSize_iff_perfect_addUniv _ (k + 1) d hd').mp (hb_step u v huv)
  have hF_nonempty : F.oddComponents.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  by_cases hcase : ∃ c ∈ F.oddComponents, 2 ≤ c.supp.ncard
  · obtain ⟨c, hc_mem, hc_ge2⟩ := hcase
    exact violator_case_edge G b k d S hF_viol c hc_mem hc_ge2 hstep'
  · push Not at hcase
    obtain ⟨c₀, hc₀_mem⟩ := hF_nonempty
    have hc₀_le1 : c₀.supp.ncard ≤ 1 := by
      have := hcase c₀ hc₀_mem
      omega
    exact violator_case_isol G b hb_active k d S hF_viol c₀ hc₀_mem hc₀_le1 hstep'

private lemma mem_pow_of_edge_mul_mem {n : ℕ} {K : Type} [Field K]
    (G : SimpleGraph (Fin n)) (hG : G ≠ ⊥) (k : ℕ) (hk : 1 ≤ k)
    (f : MvPolynomial (Fin n) K)
    (hf : ∀ u v : Fin n, G.Adj u v →
      MvPolynomial.X u * MvPolynomial.X v * f ∈ (edgeIdeal K G) ^ (k + 1)) :
    f ∈ (edgeIdeal K G) ^ k := by
  rw [mem_pow_edgeIdeal_iff]
  intro b hb
  apply isEdgeSum_of_add_edge G hG k hk b
  intro u v huv
  have hmem := (mem_pow_edgeIdeal_iff G (k + 1) _).mp (hf u v huv)
  have hsupp : b + (Finsupp.single u 1 + Finsupp.single v 1) ∈
      (MvPolynomial.X u * MvPolynomial.X v * f).support := by
    rw [MvPolynomial.mem_support_iff]
    have heq : MvPolynomial.X u * MvPolynomial.X v * f =
        MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : K) * f := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    rw [heq, add_comm b _, MvPolynomial.coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp hb
  exact hmem _ hsupp

private lemma associatedPrimes_pi_fin_subset {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ m : ℕ, associatedPrimes R (Fin m → M) ⊆ associatedPrimes R M
  | 0 => by
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.empty_subset _
  | m + 1 => by
    let e : (Fin (m + 1) → M) ≃ₗ[R] M × (Fin m → M) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; exact Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨a, g⟩ => Prod.ext rfl (by ext i; rfl)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.AssociatedPrimes.eq e, associatedPrimes.prod]
    exact Set.union_subset (Set.Subset.refl _) (associatedPrimes_pi_fin_subset m)

theorem OMA.solution : OMA.R_arxiv_2501_07319_R1.H1 := by
  classical
  intro n K _ G k hG hk
  let E := {p : Fin n × Fin n // G.Adj p.1 p.2}
  let e_equiv : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let R := MvPolynomial (Fin n) K
  let I := edgeIdeal K G
  let N := R ⧸ I ^ (k + 1)
  let φ₀ : R →ₗ[R] (Fin (Fintype.card E) → N) :=
    { toFun := fun f i =>
        Ideal.Quotient.mk (I ^ (k + 1))
          ((MvPolynomial.X (e_equiv.symm i).1.1 * MvPolynomial.X (e_equiv.symm i).1.2) * f)
      map_add' := fun f g => by
        ext i
        change Ideal.Quotient.mk (I ^ (k + 1)) _ =
          Ideal.Quotient.mk (I ^ (k + 1)) _ + Ideal.Quotient.mk (I ^ (k + 1)) _
        rw [mul_add, map_add]
      map_smul' := fun r f => by
        ext i
        change Ideal.Quotient.mk (I ^ (k + 1))
            ((MvPolynomial.X (e_equiv.symm i).1.1 * MvPolynomial.X (e_equiv.symm i).1.2) * (r • f)) =
          r • Ideal.Quotient.mk (I ^ (k + 1))
            ((MvPolynomial.X (e_equiv.symm i).1.1 * MvPolynomial.X (e_equiv.symm i).1.2) * f)
        rw [smul_eq_mul, mul_left_comm]
        exact (Submodule.Quotient.mk_smul (I ^ (k + 1)) r _).symm }
  have hker : I ^ k ≤ LinearMap.ker φ₀ := by
    intro f hf
    rw [LinearMap.mem_ker]
    ext i
    change Ideal.Quotient.mk (I ^ (k + 1)) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hed : MvPolynomial.X (e_equiv.symm i).1.1 * MvPolynomial.X (e_equiv.symm i).1.2 ∈ I :=
      Ideal.subset_span ⟨(e_equiv.symm i).1.1, (e_equiv.symm i).1.2, (e_equiv.symm i).2, rfl⟩
    rw [pow_succ']
    exact Ideal.mul_mem_mul hed hf
  let φ : (R ⧸ I ^ k) →ₗ[R] (Fin (Fintype.card E) → N) := (I ^ k).liftQ φ₀ hker
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker] at hx
    have hfx : φ₀ f = 0 := hx
    have hmem : f ∈ I ^ k := by
      apply mem_pow_of_edge_mul_mem G hG k hk f
      intro u v huv
      have hi := congrFun hfx (e_equiv ⟨(u, v), huv⟩)
      change Ideal.Quotient.mk (I ^ (k + 1)) _ = 0 at hi
      rw [Ideal.Quotient.eq_zero_iff_mem, Equiv.symm_apply_apply] at hi
      exact hi
    change (Ideal.Quotient.mk (I ^ k) f : R ⧸ I ^ k) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact (associatedPrimes.subset_of_injective hφ_inj).trans
    (associatedPrimes_pi_fin_subset (Fintype.card E))
