import OMAStatements.S_mo_467929

namespace OMA.S_mo_467929

open Finset

private lemma fiberwise_ext {n : ℕ} {A : Vertex n → Vertex n → Vertex n → Bool}
    {t₁ t₂ : EdgePos n → Mask n} (ht : t₁ = t₂)
    {g₁ : ∀ i : Vertex n, {p : Lab n // ∀ e, i ∈ (t₁ e).val ↔ entry A i p e = true}}
    {g₂ : ∀ i : Vertex n, {p : Lab n // ∀ e, i ∈ (t₂ e).val ↔ entry A i p e = true}}
    (hg : ∀ i, (g₁ i).1 = (g₂ i).1) :
    (⟨t₁, g₁⟩ : Fiberwise A) = ⟨t₂, g₂⟩ := by
  subst ht
  congr 1
  funext i
  exact Subtype.ext (hg i)

private def coherentEquivFiberwise {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) :
    Coherent A ≃ Fiberwise A where
  toFun u :=
    ⟨fun e => ⟨column A u.1 e, u.2 e⟩,
     fun i => ⟨u.1 i, fun e => by simp [column]⟩⟩
  invFun f :=
    ⟨fun i => (f.2 i).1,
     fun e => by
       have hcol : column A (fun i => (f.2 i).1) e = (f.1 e).1 := by
         ext i
         simp only [column, mem_filter, mem_univ, true_and]
         exact ((f.2 i).2 e).symm
       rw [hcol]
       exact (f.1 e).2⟩
  left_inv u := by
    ext i x
    rfl
  right_inv f := by
    rcases f with ⟨t, g⟩
    refine fiberwise_ext ?_ (fun i => rfl)
    funext e
    apply Subtype.ext
    ext i
    simp only [column, mem_filter, mem_univ, true_and]
    exact ((g i).2 e).symm

private def autSubgroup {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n) :
    Subgroup (Lab n) where
  carrier := {g : Lab n | ∀ x y, A i (g x) (g y) = A i x y}
  mul_mem' {a b} ha hb x y := by
    change A i (a (b x)) (a (b y)) = A i x y
    rw [ha (b x) (b y), hb x y]
  one_mem' x y := rfl
  inv_mem' {a} ha x y := by
    change A i (a.symm x) (a.symm y) = A i x y
    have h := ha (a.symm x) (a.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm

private lemma automs_dvd_matchCard {n : ℕ}
    (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n) (t : EdgePos n → Mask n) :
    automs A i ∣ matchCard A i t := by
  classical
  let H := autSubgroup A i
  let _ : Fintype H := Fintype.ofFinite H
  let S := {p : Lab n // ∀ e, i ∈ (t e).val ↔ entry A i p e = true}
  have hH_card : Fintype.card H = automs A i := by
    unfold automs
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun g => ⟨g.1, g.2⟩
        invFun := fun g => ⟨g.1, g.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  have hS_card : Fintype.card S = matchCard A i t := by
    unfold matchCard
    rw [← Fintype.card_subtype]
  have hact : ∀ (g : H) (p : S), ∀ e, i ∈ (t e).val ↔ entry A i ((g : Lab n) * p.1) e = true := by
    intro g p e
    have hentry : entry A i ((g : Lab n) * p.1) e = entry A i p.1 e := by
      unfold entry
      exact g.2 (p.1 e.1) (p.1 e.2)
    rw [hentry]
    exact p.2 e
  let r : S → S → Prop := fun p q => ∃ g : H, (g : Lab n) * p.1 = q.1
  let setoidS : Setoid S :=
    { r := r
      iseqv :=
        { refl := fun p => ⟨1, one_mul _⟩
          symm := fun {p q} ⟨g, hg⟩ => ⟨g⁻¹, by
            change (g⁻¹ : Lab n) * q.1 = p.1
            rw [← hg, ← mul_assoc]
            simp⟩
          trans := fun {p q w} ⟨g1, h1⟩ ⟨g2, h2⟩ => ⟨g2 * g1, by
            change ((g2 * g1 : H) : Lab n) * p.1 = w.1
            push_cast
            rw [mul_assoc, h1, h2]⟩ } }
  let Q := Quotient setoidS
  let _ : Fintype Q := Fintype.ofFinite Q
  let chooseH (q : S) : H :=
    Classical.choose (show r (Quotient.out (Quotient.mk setoidS q)) q from
      Quotient.exact (Quotient.out_eq (Quotient.mk setoidS q)))
  have chooseH_spec (q : S) :
      (chooseH q : Lab n) * (Quotient.out (Quotient.mk setoidS q)).1 = q.1 :=
    Classical.choose_spec (show r (Quotient.out (Quotient.mk setoidS q)) q from
      Quotient.exact (Quotient.out_eq (Quotient.mk setoidS q)))
  let eqv : S ≃ Q × H :=
    { toFun := fun q => (Quotient.mk setoidS q, chooseH q)
      invFun := fun ⟨c, g⟩ =>
        ⟨(g : Lab n) * (Quotient.out c).1, hact g (Quotient.out c)⟩
      left_inv := fun q => Subtype.ext (chooseH_spec q)
      right_inv := fun ⟨c, g⟩ => by
        let q' : S := ⟨(g : Lab n) * (Quotient.out c).1, hact g (Quotient.out c)⟩
        have hc : Quotient.mk setoidS q' = c := by
          trans Quotient.mk setoidS (Quotient.out c)
          · apply Quotient.sound
            exact ⟨g⁻¹, by
              change (g⁻¹ : Lab n) * ((g : Lab n) * (Quotient.out c).1) = (Quotient.out c).1
              rw [← mul_assoc]
              simp⟩
          · exact Quotient.out_eq c
        refine Prod.ext hc ?_
        apply Subtype.ext
        have hout : (Quotient.out (Quotient.mk setoidS q')).1 = (Quotient.out c).1 :=
          congrArg (fun x => (Quotient.out x).1) hc
        have hspec2 : (chooseH q' : Lab n) * (Quotient.out c).1 = q'.1 := by
          rw [← hout]
          exact chooseH_spec q'
        exact mul_right_cancel hspec2 }
  have hcard_eq : Fintype.card S = Fintype.card Q * Fintype.card H := by
    rw [Fintype.card_congr eqv, Fintype.card_prod]
  rw [← hS_card, ← hH_card, hcard_eq]
  exact dvd_mul_left _ _

lemma countCoherent_eq_sum_prod {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) :
    countCoherent A =
      ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
  have h1 : countCoherent A = Fintype.card (Coherent A) := by
    unfold countCoherent
    rw [← Fintype.card_subtype]
  have h2 : Fintype.card (Fiberwise A) =
      ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold matchCard
    rw [← Fintype.card_subtype]
  rw [h1, Fintype.card_congr (coherentEquivFiberwise A), h2]

end OMA.S_mo_467929

theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _hn A
  have hcount := OMA.S_mo_467929.countCoherent_eq_sum_prod A
  refine ⟨⟨OMA.S_mo_467929.coherentEquivFiberwise A⟩, hcount, ?_⟩
  rw [hcount]
  refine Finset.dvd_sum fun t _ => ?_
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => OMA.S_mo_467929.automs_dvd_matchCard A i t
