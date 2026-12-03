import OMAStatements.S_mo_126796

-- Problem: Master theorem for probabilistically inspired recurrences
-- Upstream: formal-conjectures statements/mo-126796.lean:0 (declaration OMA.S_mo_126796.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_126796_proof

open Finset OMA.S_mo_126796 OMA.S_mo_126796.GridWalk
open scoped Matrix

private lemma height_retreat_lt {s : Point} (hs : interior s) (m : Move) :
    height (retreat s m) < height s := by
  rcases hs with ⟨h1, h2, h3⟩
  cases m <;> simp [retreat, step, height] <;> omega

private lemma height_retreat_le (s : Point) (m : Move) :
    height (retreat s m) ≤ height s := by
  cases m <;> simp [retreat, step, height] <;> omega

private lemma value_eq_of_le (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ N s, height s ≤ N → value p b N s = value p b (height s) s := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro s hs
    cases N with
    | zero =>
      have h0 : height s = 0 := Nat.le_zero.mp hs
      rw [h0]
    | succ k =>
      by_cases h_int : interior s
      · have hpos : 0 < height s := by
          rcases h_int with ⟨h1, _, _⟩
          simp [height]; omega
        obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hh]
        simp only [value, if_pos h_int]
        congr 1
        ext m
        have hlt : height (retreat s m) < height s := height_retreat_lt h_int m
        have hk1 : height (retreat s m) ≤ k := by omega
        have hh1 : height (retreat s m) ≤ h := by omega
        rw [ih k (by omega) _ hk1, ih h (by omega) _ hh1]
      · cases h_eq : height s with
        | zero => simp [value, h_int]
        | succ h => simp [value, h_int]

private lemma solution_isSolution (p : Point → Move → ℝ) (b : Point → ℝ) :
    IsSolution p b (solution p b) := by
  constructor
  · intro s h_not
    unfold solution
    cases h_eq : height s with
    | zero => simp [value]
    | succ h => simp [value, h_not]
  · intro s h_int
    unfold solution
    have hpos : 0 < height s := by
      rcases h_int with ⟨h1, _, _⟩
      simp [height]; omega
    obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    conv_lhs => rw [hh, value]
    simp only [if_pos h_int]
    congr 1
    ext m
    have hlt : height (retreat s m) < height s := height_retreat_lt h_int m
    have hm : height (retreat s m) ≤ h := by omega
    rw [value_eq_of_le p b h (retreat s m) hm]

private lemma solution_unique (p : Point → Move → ℝ) (b f g : Point → ℝ)
    (hf : IsSolution p b f) (hg : IsSolution p b g) : f = g := by
  ext s
  have key : ∀ n s, height s ≤ n → f s = g s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have hnot : ¬ interior s := by
        intro ⟨h1, _, _⟩
        simp [height] at hs
        omega
      rw [hf.1 s hnot, hg.1 s hnot]
    | succ k ih =>
      intro s hs
      by_cases h_int : interior s
      · rw [hf.2 s h_int, hg.2 s h_int]
        congr 1
        ext m
        have hlt := height_retreat_lt h_int m
        rw [ih (retreat s m) (by omega)]
      · rw [hf.1 s h_int, hg.1 s h_int]
  exact key (height s) s le_rfl

private lemma part1 (p : Point → Move → ℝ) (b : Point → ℝ) : ∃! f, IsSolution p b f :=
  ⟨solution p b, solution_isSolution p b, fun _ hf => solution_unique p b _ _ hf (solution_isSolution p b)⟩

private def finSuccEquiv (N : ℕ) : (Fin (N + 1) → Move) ≃ Move × (Fin N → Move) where
  toFun w := (w 0, Fin.tail w)
  invFun p := Fin.cons p.1 p.2
  left_inv w := Fin.cons_self_tail w
  right_inv p := by ext <;> simp

private lemma pathSum_noninterior (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ N s, ¬ interior s →
      (∑ w : Fin N → Move, weight p N s w * b (endpoint N s w)) = b s := by
  intro N
  induction N with
  | zero =>
    intro s _
    simp [weight, endpoint]
  | succ k ih =>
    intro s hs
    rw [Fintype.sum_equiv (finSuccEquiv k) _ (fun x =>
      coefficient p s x.1 * weight p k (next s x.1) x.2 * b (endpoint k (next s x.1) x.2))]
    · rw [Fintype.sum_prod_type]
      simp only [next, if_neg hs, coefficient, if_neg hs]
      have htail : ∀ m : Move,
          (∑ x : Fin k → Move, (if m = Move.x then (1 : ℝ) else 0) * weight p k s x * b (endpoint k s x)) =
          (if m = Move.x then (1 : ℝ) else 0) * b s := by
        intro m
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [ih s hs]
      simp_rw [htail]
      simp
    · intro w
      simp [finSuccEquiv, weight, endpoint, mul_assoc]

private lemma pathSum_of_le (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) :
    ∀ N s, height s ≤ N →
      f s = ∑ w : Fin N → Move, weight p N s w * b (endpoint N s w) := by
  intro N
  induction N with
  | zero =>
    intro s hs
    have hnot : ¬ interior s := by
      intro ⟨h1, _, _⟩
      simp [height] at hs; omega
    rw [hf.1 s hnot]
    simp [weight, endpoint]
  | succ k ih =>
    intro s hs
    by_cases h_int : interior s
    · rw [hf.2 s h_int]
      symm
      rw [Fintype.sum_equiv (finSuccEquiv k) _ (fun x =>
        coefficient p s x.1 * weight p k (next s x.1) x.2 * b (endpoint k (next s x.1) x.2))]
      · rw [Fintype.sum_prod_type]
        simp only [next, if_pos h_int, coefficient, if_pos h_int]
        congr 1
        ext m
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hlt := height_retreat_lt h_int m
        rw [← ih (retreat s m) (by omega)]
      · intro w
        simp [finSuccEquiv, weight, endpoint, mul_assoc]
    · rw [hf.1 s h_int, pathSum_noninterior p b (k + 1) s h_int]

private lemma part2_path_and_hit (p : Point → Move → ℝ) (b f : Point → ℝ)
    (hf : IsSolution p b f) (s : Point) :
    f s = ∑ w : Fin (height s) → Move, weight p (height s) s w * b (endpoint (height s) s w) ∧
    f s = ∑ z ∈ exits s, hit p s z * b z := by
  have h1 := pathSum_of_le p b f hf (height s) s le_rfl
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold exits hit
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (height s) → Move)))
    (t := Finset.univ.image (endpoint (height s) s))
    (g := endpoint (height s) s)
    (fun w _ => Finset.mem_image_of_mem _ (Finset.mem_univ w))
    (fun w => weight p (height s) s w * b (endpoint (height s) s w))
  rw [← hfib]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [Finset.sum_mul, Finset.sum_filter]
  congr 1
  ext w
  split_ifs with hw
  · rw [hw]
  · simp

private lemma cell_retreat_mem_iff {s : Point} (u : GridMatrix.Cell s) (m : Move) :
    retreat u.1 m ∈ Finset.Icc (1, 1, 1) s ↔ interior (retreat u.1 m) := by
  have hu := Finset.mem_Icc.mp u.2
  have hu1 : 1 ≤ u.1.1 ∧ 1 ≤ u.1.2.1 ∧ 1 ≤ u.1.2.2 := ⟨hu.1.1, hu.1.2.1, hu.1.2.2⟩
  have hu2 : u.1.1 ≤ s.1 ∧ u.1.2.1 ≤ s.2.1 ∧ u.1.2.2 ≤ s.2.2 := ⟨hu.2.1, hu.2.2.1, hu.2.2.2⟩
  simp only [Finset.mem_Icc, Prod.le_def, GridWalk.interior]
  cases m <;> simp [retreat, step] <;> omega

private lemma cell_interior {s : Point} (u : GridMatrix.Cell s) : interior u.1 := by
  have hu := Finset.mem_Icc.mp u.2
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2⟩

private lemma part2_matrix (p : Point → Move → ℝ) (b f : Point → ℝ)
    (hf : IsSolution p b f) (s : Point) :
    (fun u : GridMatrix.Cell s => f u.val) =
      (1 - GridMatrix.transition s p)⁻¹ *ᵥ GridMatrix.boundaryTerm s p b := by
  set M := (1 : Matrix (GridMatrix.Cell s) (GridMatrix.Cell s) ℝ) - GridMatrix.transition s p
  have hmul : M *ᵥ (fun u : GridMatrix.Cell s => f u.val) = GridMatrix.boundaryTerm s p b := by
    ext u
    simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    have hu_int : interior u.val := cell_interior u
    rw [hf.2 u.val hu_int]
    unfold GridMatrix.transition GridMatrix.boundaryTerm
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ m : Move,
        (∑ t : GridMatrix.Cell s, (if retreat u.val m = t.val then p u.val m else 0) * f t.val) =
        if interior (retreat u.val m) then p u.val m * f (retreat u.val m) else 0 := by
      intro m
      by_cases hm : interior (retreat u.val m)
      · have hmem : retreat u.val m ∈ Finset.Icc (1, 1, 1) s := (cell_retreat_mem_iff u m).mpr hm
        rw [if_pos hm]
        let t₀ : GridMatrix.Cell s := ⟨retreat u.val m, hmem⟩
        rw [Finset.sum_eq_single t₀]
        · simp [t₀]
        · intro t _ hne
          have hne' : retreat u.val m ≠ t.val := fun heq => hne (Subtype.ext heq.symm)
          simp [hne']
        · intro hnot
          exact absurd (Finset.mem_univ t₀) hnot
      · rw [if_neg hm]
        apply Finset.sum_eq_zero
        intro t _
        have hne : retreat u.val m ≠ t.val := by
          intro heq
          exact hm (heq ▸ cell_interior t)
        simp [hne]
    simp_rw [hterm]
    rw [sub_eq_iff_eq_add', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    by_cases hm : interior (retreat u.val m)
    · simp [hm]
    · simp [hm, hf.1 _ hm]
  have hinj : ∀ v : GridMatrix.Cell s → ℝ, M *ᵥ v = 0 → v = 0 := by
    intro v hv
    have key : ∀ n (u : GridMatrix.Cell s), height u.val ≤ n → v u = 0 := by
      intro n
      induction n with
      | zero =>
        intro u hu
        have h_int := cell_interior u
        rcases h_int with ⟨h1, _, _⟩
        simp [height] at hu; omega
      | succ k ih =>
        intro u hu
        have hrow := congrFun hv u
        simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply] at hrow
        have hvu : v u = (GridMatrix.transition s p *ᵥ v) u := sub_eq_zero.mp hrow
        rw [hvu]
        apply Finset.sum_eq_zero
        intro t _
        simp only [GridMatrix.transition, Matrix.of_apply]
        by_cases hlt : height t.val < height u.val
        · rw [ih t (by omega), mul_zero]
        · have hzero : (∑ m : Move, if retreat u.val m = t.val then p u.val m else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro m _
            have hne : retreat u.val m ≠ t.val := by
              intro heq
              have hlt' := height_retreat_lt (cell_interior u) m
              rw [heq] at hlt'
              exact hlt hlt'
            simp [hne]
          rw [hzero, zero_mul]
    ext u
    exact key (height u.val) u le_rfl
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hinj v hmv)
  calc
    (fun u : GridMatrix.Cell s => f u.val) = (1 : Matrix (GridMatrix.Cell s) (GridMatrix.Cell s) ℝ) *ᵥ (fun u : GridMatrix.Cell s => f u.val) := by
      rw [Matrix.one_mulVec]
    _ = (M⁻¹ * M) *ᵥ (fun u : GridMatrix.Cell s => f u.val) := by
      rw [Matrix.nonsing_inv_mul M hdet]
    _ = M⁻¹ *ᵥ (M *ᵥ (fun u : GridMatrix.Cell s => f u.val)) := by
      rw [Matrix.mulVec_mulVec]
    _ = M⁻¹ *ᵥ GridMatrix.boundaryTerm s p b := by
      rw [hmul]

private lemma weight_nonneg (p : Point → Move → ℝ)
    (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m) :
    ∀ N s w, 0 ≤ weight p N s w := by
  intro N
  induction N with
  | zero => intro s w; simp [weight]
  | succ k ih =>
    intro s w
    simp only [weight]
    refine mul_nonneg ?_ (ih _ _)
    unfold coefficient
    split_ifs with h1 h2
    · exact hp s h1 (w 0)
    · norm_num
    · norm_num

private lemma endpoint_noninterior (s : Point) :
    ∀ N u w, height u ≤ N → ¬ interior (endpoint N u w) := by
  intro N
  induction N with
  | zero =>
    intro u w hu
    intro ⟨h1, _, _⟩
    dsimp [endpoint] at h1
    simp [height] at hu; omega
  | succ k ih =>
    intro u w hu
    by_cases h_int : interior u
    · simp only [endpoint, next, if_pos h_int]
      have hlt := height_retreat_lt h_int (w 0)
      exact ih _ _ (by omega)
    · have aux : ∀ M t (v : Fin M → Move), ¬ interior t → ¬ interior (endpoint M t v) := by
        intro M
        induction M with
        | zero => intro t v ht; simpa [endpoint] using ht
        | succ m ihm =>
          intro t v ht
          simp only [endpoint, next, if_neg ht]
          exact ihm t _ ht
      exact aux (k + 1) u w h_int

private lemma part3 (p : Point → Move → ℝ)
    (hp_nonneg : ∀ s, interior s → ∀ m, 0 ≤ p s m)
    (hp_sum : ∀ s, interior s → ∑ m, p s m = 1) (s : Point) :
    (∀ z, 0 ≤ hit p s z) ∧ (∑ z ∈ exits s, hit p s z) = 1 ∧
    (∀ z ∈ exits s, ¬ interior z) ∧
    ∀ b : Point → ℝ, (∀ z, ¬ interior z → 0 ≤ b z ∧ b z ≤ 1) →
      0 ≤ solution p b s ∧ solution p b s ≤ 1 := by
  have h_hit_nonneg : ∀ z, 0 ≤ hit p s z := by
    intro z
    apply Finset.sum_nonneg
    intro w _
    split_ifs
    · exact weight_nonneg p hp_nonneg _ _ _
    · exact le_rfl
  have h_one_sol : IsSolution p (fun _ => 1) (fun _ => 1) := by
    constructor
    · intro _ _; rfl
    · intro u hu; simp [hp_sum u hu]
  have h_sum_hit : (∑ z ∈ exits s, hit p s z) = 1 := by
    have h := (part2_path_and_hit p (fun _ => 1) (fun _ => 1) h_one_sol s).2
    simpa using h.symm
  have h_exits : ∀ z ∈ exits s, ¬ interior z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
    exact endpoint_noninterior s (height s) s w le_rfl
  refine ⟨h_hit_nonneg, h_sum_hit, h_exits, ?_⟩
  intro b hb
  have h_sol := (part2_path_and_hit p b (solution p b) (solution_isSolution p b) s).2
  rw [h_sol]
  constructor
  · apply Finset.sum_nonneg
    intro z hz
    exact mul_nonneg (h_hit_nonneg z) (hb z (h_exits z hz)).1
  · calc
      ∑ z ∈ exits s, hit p s z * b z ≤ ∑ z ∈ exits s, hit p s z * 1 := by
        apply Finset.sum_le_sum
        intro z hz
        exact mul_le_mul_of_nonneg_left (hb z (h_exits z hz)).2 (h_hit_nonneg z)
      _ = 1 := by simpa using h_sum_hit

private lemma step_pos (m : Move) : 0 < height (step m) := by
  cases m <;> simp [step, height]

private lemma step_le_one (m : Move) :
    (step m).1 ≤ 1 ∧ (step m).2.1 ≤ 1 ∧ (step m).2.2 ≤ 1 := by
  cases m <;> simp [step]

private lemma height_add (a b : Point) : height (a + b) = height a + height b := by
  simp [height]; ring

private lemma height_nsmul (k : ℕ) (a : Point) : height (k • a) = k * height a := by
  simp [height]; ring

private lemma step_le_iff_retreat (d : Point) (m : Move) :
    step m ≤ d ↔ retreat d m + step m = d := by
  cases m <;> simp [step, retreat, Prod.le_def, Prod.ext_iff] <;> omega

private lemma single_coeff (a d : Point) (r : ℝ) :
    (AddMonoidAlgebra.single a r).coeff d = if a = d then r else 0 := by
  change (Finsupp.single a r) d = if a = d then r else 0
  exact Finsupp.single_apply

private lemma part5 (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
      if GridGreen.displacement k = d then GridGreen.weight p k else 0 := by
  unfold GridGreen.stepPolynomial
  rw [Finset.sum_pow_eq_sum_piAntidiag, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hnsmul : ∀ (n : ℕ) (g : GridGreen.Polynomial),
      (n • g).coeff d = (n : ℝ) * g.coeff d := by
    intro n g
    have h1 : n • g = ∑ _ ∈ Finset.range n, g := by
      rw [Finset.sum_const, Finset.card_range]
    rw [h1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [← nsmul_eq_mul, hnsmul]
  have hprod : (∏ m : Move, (AddMonoidAlgebra.single (step m) (p m)) ^ k m) =
      AddMonoidAlgebra.single (GridGreen.displacement k) (∏ m : Move, p m ^ k m) := by
    unfold GridGreen.displacement
    simp_rw [AddMonoidAlgebra.single_pow]
    induction (Finset.univ : Finset Move) using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rfl
    | @insert m s hm ih =>
      rw [Finset.prod_insert hm, Finset.prod_insert hm, Finset.sum_insert hm, ih,
        AddMonoidAlgebra.single_mul_single]
  rw [hprod, single_coeff]
  unfold GridGreen.weight
  split_ifs with h
  · rfl
  · simp

private lemma coeff_stepPoly_gt_height (p : Move → ℝ) (j : ℕ) (d : Point) (h : height d < j) :
    (GridGreen.stepPolynomial p ^ j).coeff d = 0 := by
  rw [part5]
  apply Finset.sum_eq_zero
  intro k hk
  split_ifs with hd
  · exfalso
    have hsum : ∑ m : Move, k m = j := (mem_piAntidiag.mp hk).1
    have hge : j ≤ height d := by
      rw [← hd, ← hsum]
      unfold GridGreen.displacement
      have hlin : height (∑ m : Move, k m • step m) = ∑ m : Move, k m * height (step m) := by
        induction (Finset.univ : Finset Move) using Finset.induction_on with
        | empty => simp [height]
        | @insert m s hm ih =>
          rw [Finset.sum_insert hm, Finset.sum_insert hm, height_add, ih, height_nsmul]
      rw [hlin]
      apply Finset.sum_le_sum
      intro m _
      exact Nat.le_mul_of_pos_right _ (step_pos m)
    omega
  · rfl

private lemma coeff_stepPoly_succ (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ (j + 1)).coeff d =
      ∑ m : Move, if step m ≤ d then p m * (GridGreen.stepPolynomial p ^ j).coeff (retreat d m) else 0 := by
  rw [pow_succ']
  set g := GridGreen.stepPolynomial p ^ j
  rw [GridGreen.stepPolynomial, Finset.sum_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro m _
  have hg : g = ∑ d' ∈ g.coeff.support, AddMonoidAlgebra.single d' (g.coeff d') :=
    (AddMonoidAlgebra.sum_coeff_single g).symm
  conv_lhs => rw [hg, Finset.mul_sum]
  simp_rw [AddMonoidAlgebra.single_mul_single]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [single_coeff]
  by_cases hm : step m ≤ d
  · rw [if_pos hm]
    have huniq : ∀ d' : Point, (step m + d' = d ↔ d' = retreat d m) := by
      intro d'
      cases m <;> simp [step, retreat, Prod.le_def, Prod.ext_iff] at hm ⊢ <;> omega
    simp_rw [huniq]
    by_cases hmem : retreat d m ∈ g.coeff.support
    · rw [Finset.sum_eq_single (retreat d m)]
      · simp
      · intro d' _ hne; simp [hne]
      · intro hnot; exact absurd hmem hnot
    · have hc0 : g.coeff (retreat d m) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hc0, mul_zero]
      apply Finset.sum_eq_zero
      intro d' hd'
      split_ifs with heq
      · subst heq; exact absurd hd' hmem
      · rfl
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro d' _
    have hne : step m + d' ≠ d := by
      cases m <;> simp [step, Prod.le_def, Prod.ext_iff] at hm ⊢ <;> omega
    simp [hne]

private lemma green_zero (p : Move → ℝ) : GridGreen.green p (0, 0, 0) = 1 := by
  unfold GridGreen.green
  rw [show height (0, 0, 0) = 0 from rfl, Finset.sum_range_one, pow_zero]
  change (AddMonoidAlgebra.single (0, 0, 0) (1 : ℝ)).coeff (0, 0, 0) = 1
  rw [single_coeff, if_pos rfl]

private lemma green_rec (p : Move → ℝ) (d : Point) (hd : d ≠ (0, 0, 0)) :
    GridGreen.green p d =
      ∑ m : Move, if step m ≤ d then p m * GridGreen.green p (retreat d m) else 0 := by
  unfold GridGreen.green
  have hpos : 0 < height d := by
    simp only [height]
    by_contra h0
    apply hd
    ext <;> simp <;> omega
  rw [Finset.sum_range_succ']
  have hc0 : (GridGreen.stepPolynomial p ^ 0).coeff d = 0 := by
    rw [pow_zero]
    change (AddMonoidAlgebra.single (0, 0, 0) (1 : ℝ)).coeff d = 0
    rw [single_coeff, if_neg (Ne.symm hd)]
  rw [hc0, add_zero]
  simp_rw [coeff_stepPoly_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro m _
  by_cases hm : step m ≤ d
  · simp only [if_pos hm, ← Finset.mul_sum]
    congr 1
    have hlt : height (retreat d m) < height d := by
      cases m <;> simp [step, retreat, Prod.le_def, height] at hm ⊢ <;> omega
    have hsplit : Finset.range (height d) =
        Finset.range (height (retreat d m) + 1) ∪
          Finset.Ico (height (retreat d m) + 1) (height d) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
    have hzero : (∑ j ∈ Finset.Ico (height (retreat d m) + 1) (height d),
        (GridGreen.stepPolynomial p ^ j).coeff (retreat d m)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact coeff_stepPoly_gt_height p j (retreat d m) (Finset.mem_Ico.mp hj).1
    rw [hzero, add_zero]
  · simp [hm]

private lemma point_sub_retreat (s d' : Point) (m : Move) :
    s - (d' + step m) = retreat s m - d' := by
  cases m <;> simp [step, retreat, Prod.ext_iff] <;> omega

private lemma noninterior_sub_noninterior {u d' : Point} (hu : ¬ interior u) :
    ¬ interior (u - d') := by
  intro ⟨h1, h2, h3⟩
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3
  apply hu
  refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma part4 (p : Move → ℝ) (b f : Point → ℝ)
    (hf : IsSolution (fun _ => p) b f) :
    ∀ s, interior s →
      f s = ∑ d ∈ Finset.Iic s, GridGreen.green p d * GridGreen.lastStep p b (s - d) := by
  have key : ∀ n s, height s ≤ n → interior s →
      f s = ∑ d ∈ Finset.Iic s, GridGreen.green p d * GridGreen.lastStep p b (s - d) := by
    intro n
    induction n with
    | zero =>
      intro s hs h_int
      rcases h_int with ⟨h1, _, _⟩
      simp [height] at hs; omega
    | succ k ih =>
      intro s hs h_int
      rw [hf.2 s h_int]
      have h0mem : (0, 0, 0) ∈ Finset.Iic s := by
        simp [Finset.mem_Iic, Prod.le_def]
      symm
      rw [← Finset.add_sum_erase _ _ h0mem]
      have h0term : GridGreen.green p (0, 0, 0) * GridGreen.lastStep p b (s - (0, 0, 0)) =
          GridGreen.lastStep p b s := by
        rw [green_zero, one_mul]
        have hsub0 : s - (0, 0, 0) = s := by ext <;> simp
        rw [hsub0]
      rw [h0term]
      have hrec : ∑ d ∈ (Finset.Iic s).erase (0, 0, 0),
            GridGreen.green p d * GridGreen.lastStep p b (s - d) =
          ∑ d ∈ (Finset.Iic s).erase (0, 0, 0),
            ∑ m : Move, if step m ≤ d then
              p m * (GridGreen.green p (retreat d m) * GridGreen.lastStep p b (s - d)) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro d hd
        rw [green_rec p d (Finset.ne_of_mem_erase hd), Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro m _
        split_ifs
        · ring
        · simp
      rw [hrec, Finset.sum_comm]
      have hmove : ∀ m : Move,
          (∑ d ∈ (Finset.Iic s).erase (0, 0, 0),
            if step m ≤ d then
              p m * (GridGreen.green p (retreat d m) * GridGreen.lastStep p b (s - d)) else 0) =
          if interior (retreat s m) then p m * f (retreat s m) else 0 := by
        intro m
        rw [← Finset.sum_filter]
        have hfilt : ((Finset.Iic s).erase (0, 0, 0)).filter (fun d => step m ≤ d) =
            (Finset.Iic (retreat s m)).image (fun d' => d' + step m) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Iic, Finset.mem_image]
          have hds_iff : ∀ a b : Point, a ≤ b ↔ a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2 := by
            intro a b; simp [Prod.le_def]
          have hpeq : ∀ a b : Point, a = b ↔ a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 := by
            intro a b; simp [Prod.ext_iff]
          have hadd : ∀ a b : Point, (a + b).1 = a.1 + b.1 ∧
              (a + b).2.1 = a.2.1 + b.2.1 ∧ (a + b).2.2 = a.2.2 + b.2.2 := by
            intro a b; exact ⟨rfl, rfl, rfl⟩
          have hret : ∀ a : Point, (retreat a m).1 = a.1 - (step m).1 ∧
              (retreat a m).2.1 = a.2.1 - (step m).2.1 ∧
              (retreat a m).2.2 = a.2.2 - (step m).2.2 := by
            intro a; cases m <;> exact ⟨rfl, rfl, rfl⟩
          have hstep_pos : 0 < (step m).1 + (step m).2.1 + (step m).2.2 := by
            cases m <;> simp [step]
          have hstep_le : (step m).1 ≤ 1 ∧ (step m).2.1 ≤ 1 ∧ (step m).2.2 ≤ 1 := step_le_one m
          constructor
          · rintro ⟨⟨_, hds⟩, hmd⟩
            rw [hds_iff] at hds hmd
            refine ⟨retreat d m, ?_, ?_⟩
            · have hr := hret d
              have hrs := hret s
              rw [hds_iff, hr.1, hr.2.1, hr.2.2, hrs.1, hrs.2.1, hrs.2.2]
              omega
            · have ha := hadd (retreat d m) (step m)
              have hr := hret d
              rw [hpeq, ha.1, ha.2.1, ha.2.2, hr.1, hr.2.1, hr.2.2]
              omega
          · rintro ⟨d', hd', rfl⟩
            rw [hds_iff] at hd'
            have ha := hadd d' (step m)
            have hrs := hret s
            have ⟨hs1, hs2, hs3⟩ := h_int
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro heq
              rw [hpeq, ha.1, ha.2.1, ha.2.2] at heq
              simp only at heq
              omega
            · rw [hds_iff, ha.1, ha.2.1, ha.2.2]; omega
            · rw [hds_iff, ha.1, ha.2.1, ha.2.2]; omega
        rw [hfilt, Finset.sum_image (fun _ _ _ _ hxy => add_right_cancel hxy)]
        have hsimpl : ∀ d' ∈ Finset.Iic (retreat s m),
            p m * (GridGreen.green p (retreat (d' + step m) m) *
              GridGreen.lastStep p b (s - (d' + step m))) =
            p m * (GridGreen.green p d' * GridGreen.lastStep p b (retreat s m - d')) := by
          intro d' _
          have hr : retreat (d' + step m) m = d' := by
            cases m <;> simp [step, retreat]
          rw [hr, point_sub_retreat]
        rw [Finset.sum_congr rfl hsimpl, ← Finset.mul_sum]
        by_cases hm : interior (retreat s m)
        · rw [if_pos hm]
          have hlt := height_retreat_lt h_int m
          rw [← ih (retreat s m) (by omega) hm]
        · rw [if_neg hm]
          have hsum0 : (∑ d' ∈ Finset.Iic (retreat s m),
              GridGreen.green p d' * GridGreen.lastStep p b (retreat s m - d')) = 0 := by
            apply Finset.sum_eq_zero
            intro d' _
            have hnon : ¬ interior (retreat s m - d') := noninterior_sub_noninterior hm
            simp [GridGreen.lastStep, hnon]
          rw [hsum0, mul_zero]
      simp_rw [hmove]
      unfold GridGreen.lastStep
      rw [if_pos h_int, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro m _
      by_cases hm : interior (retreat s m)
      · simp [hm]
      · simp [hm, hf.1 _ hm]
  intro s hs
  exact key (height s) s le_rfl hs

private lemma part6 (c : ℝ) (a : ℝ × ℝ × ℝ)
    (h : ∀ s, interior s → 0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) :
    a = (0, 0, 0) := by
  have h111 := h (1, 1, 1) (by simp [GridWalk.interior])
  have ha1 : a.1 = 0 := by
    by_contra hne
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |a.1|)
    have hN1 := h (N + 1, 1, 1) (by simp [GridWalk.interior])
    have hdiff : |(N : ℝ) * a.1| ≤ 1 := by
      have heq : GridAffine.affine c a (N + 1, 1, 1) - GridAffine.affine c a (1, 1, 1) =
          (N : ℝ) * a.1 := by
        simp [GridAffine.affine]; ring
      rw [← heq, abs_le]
      constructor <;> linarith
    have habs : 0 < |a.1| := abs_pos.mpr hne
    have hlt : 1 < (N : ℝ) * |a.1| := (div_lt_iff₀ habs).mp hN
    rw [abs_mul, Nat.abs_cast] at hdiff
    linarith
  have ha2 : a.2.1 = 0 := by
    by_contra hne
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |a.2.1|)
    have hN1 := h (1, N + 1, 1) (by simp [GridWalk.interior])
    have hdiff : |(N : ℝ) * a.2.1| ≤ 1 := by
      have heq : GridAffine.affine c a (1, N + 1, 1) - GridAffine.affine c a (1, 1, 1) =
          (N : ℝ) * a.2.1 := by
        simp [GridAffine.affine]; ring
      rw [← heq, abs_le]
      constructor <;> linarith
    have habs : 0 < |a.2.1| := abs_pos.mpr hne
    have hlt : 1 < (N : ℝ) * |a.2.1| := (div_lt_iff₀ habs).mp hN
    rw [abs_mul, Nat.abs_cast] at hdiff
    linarith
  have ha3 : a.2.2 = 0 := by
    by_contra hne
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |a.2.2|)
    have hN1 := h (1, 1, N + 1) (by simp [GridWalk.interior])
    have hdiff : |(N : ℝ) * a.2.2| ≤ 1 := by
      have heq : GridAffine.affine c a (1, 1, N + 1) - GridAffine.affine c a (1, 1, 1) =
          (N : ℝ) * a.2.2 := by
        simp [GridAffine.affine]; ring
      rw [← heq, abs_le]
      constructor <;> linarith
    have habs : 0 < |a.2.2| := abs_pos.mpr hne
    have hlt : 1 < (N : ℝ) * |a.2.2| := (div_lt_iff₀ habs).mp hN
    rw [abs_mul, Nat.abs_cast] at hdiff
    linarith
  ext <;> assumption

private lemma affine_1d_bounds (A B l h : ℝ) {x M : ℕ} (hx1 : 1 ≤ x) (hxM : x ≤ M)
    (h1 : l ≤ A + B * (1 : ℕ) ∧ A + B * (1 : ℕ) ≤ h)
    (hM : l ≤ A + B * (M : ℕ) ∧ A + B * (M : ℕ) ≤ h) :
    l ≤ A + B * (x : ℕ) ∧ A + B * (x : ℕ) ≤ h := by
  have hx1r : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hxMr : (x : ℝ) ≤ (M : ℝ) := by exact_mod_cast hxM
  simp only [Nat.cast_one] at h1
  by_cases hB : 0 ≤ B
  · constructor <;> nlinarith
  · have hB' : B ≤ 0 := le_of_not_ge hB
    constructor <;> nlinarith

private lemma part7 (top : Point) (htop : interior top) (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ) :
    (∀ s, GridAffine.inBox top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
    (∀ s, GridAffine.corner top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) := by
  rcases htop with ⟨ht1, ht2, ht3⟩
  constructor
  · intro hbox s hs
    rcases hs with ⟨hs1, hs2, hs3⟩
    apply hbox
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rcases hs3 with h3 | h3 <;> omega
  · intro hcor s hs
    rcases hs with ⟨⟨hs1, hs2, hs3⟩, hm1, hm2, hm3⟩
    have step1 : ∀ j k, (j = 1 ∨ j = top.2.1) → (k = 1 ∨ k = top.2.2) →
        l ≤ GridAffine.affine c a (s.1, j, k) ∧ GridAffine.affine c a (s.1, j, k) ≤ h := by
      intro j k hj hk
      have h1 := hcor (1, j, k) ⟨Or.inl rfl, hj, hk⟩
      have hM := hcor (top.1, j, k) ⟨Or.inr rfl, hj, hk⟩
      have key := affine_1d_bounds (c + a.2.1 * j + a.2.2 * k) a.1 l h hs1 hm1
        (by convert h1 using 2 <;> simp [GridAffine.affine] <;> ring)
        (by convert hM using 2 <;> simp [GridAffine.affine] <;> ring)
      convert key using 2 <;> simp [GridAffine.affine] <;> ring
    have step2 : ∀ k, (k = 1 ∨ k = top.2.2) →
        l ≤ GridAffine.affine c a (s.1, s.2.1, k) ∧ GridAffine.affine c a (s.1, s.2.1, k) ≤ h := by
      intro k hk
      have h1 := step1 1 k (Or.inl rfl) hk
      have hM := step1 top.2.1 k (Or.inr rfl) hk
      have key := affine_1d_bounds (c + a.1 * s.1 + a.2.2 * k) a.2.1 l h hs2 hm2
        (by convert h1 using 2 <;> simp [GridAffine.affine] <;> ring)
        (by convert hM using 2 <;> simp [GridAffine.affine] <;> ring)
      convert key using 2 <;> simp [GridAffine.affine] <;> ring
    have h1 := step2 1 (Or.inl rfl)
    have hM := step2 top.2.2 (Or.inr rfl)
    have key := affine_1d_bounds (c + a.1 * s.1 + a.2.1 * s.2.1) a.2.2 l h hs3 hm3
      (by convert h1 using 2 <;> simp [GridAffine.affine])
      (by convert hM using 2 <;> simp [GridAffine.affine])
    convert key using 2 <;> simp [GridAffine.affine]

end OMA.S_mo_126796_proof

theorem OMA.solution : type_of% @OMA.S_mo_126796.main := by
  refine ⟨OMA.S_mo_126796_proof.part1, ?_, OMA.S_mo_126796_proof.part3,
    OMA.S_mo_126796_proof.part4, OMA.S_mo_126796_proof.part5,
    OMA.S_mo_126796_proof.part6, OMA.S_mo_126796_proof.part7⟩
  intro p b f hf s
  have h12 := OMA.S_mo_126796_proof.part2_path_and_hit p b f hf s
  exact ⟨h12.1, h12.2, OMA.S_mo_126796_proof.part2_matrix p b f hf s⟩

