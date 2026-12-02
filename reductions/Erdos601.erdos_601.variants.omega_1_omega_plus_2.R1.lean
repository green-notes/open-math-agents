import FormalConjectures.ErdosProblems.«601»

-- Reduction Erdos601.erdos_601.variants.omega_1_omega_plus_2.R1 of Erdos-Hajnal-Milner conjecture at omega_1^(omega+2)
-- Credit: @green-notes
-- Separates the Erdos-Hajnal-Milner (1970) theorem for limit ordinals below omega_1^(omega+2) (H1, provable) from lifting independent sets of all smaller limit order types in a P_infty-free graph on omega_1^(omega+2) (H2), transferring subgraphs via OrderIso and universe lifting.

namespace OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1

open Cardinal Ordinal SimpleGraph

private lemma indep_of_lt_of_no_path {α β : Ordinal.{0}} (hαβ : α < β)
    (G : SimpleGraph β.ToType)
    (hnopath : ¬ ∃ f : ℕ → β.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)))
    (hEHM : Erdos601.HasPathOrIndepSetOfType α) :
    ∃ s : Set β.ToType, G.IsIndepSet s ∧ typeLT s = α := by
  let f : α.ToType → β.ToType := fun x =>
    Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x).1,
      Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp (Ordinal.ToType.mk.symm x).2) hαβ)⟩
  have hf_strict : StrictMono f := by
    intro x y hxy
    change Ordinal.ToType.mk _ < Ordinal.ToType.mk _
    rw [Ordinal.ToType.mk.lt_iff_lt, Subtype.mk_lt_mk]
    exact Ordinal.ToType.mk.symm.lt_iff_lt.mpr hxy
  have hf_inj : Function.Injective f := hf_strict.injective
  have hsub := hEHM (G.comap f)
  rcases hsub with ⟨g, hg_inj, hg_adj⟩ | ⟨s, hs_indep, hs_type⟩
  · exfalso
    exact hnopath ⟨fun n => f (g n), hf_inj.comp hg_inj, hg_adj⟩
  · refine ⟨f '' s, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hs_indep hx hy (fun h => hxy (congrArg f h))
    · let e : s ≃o (f '' s : Set β.ToType) :=
        { toEquiv := Equiv.Set.imageOfInjOn f s hf_inj.injOn
          map_rel_iff' := by
            intro a b
            exact hf_strict.le_iff_le }
      rw [← OrderIso.ordinalType_congr e, hs_type]

private lemma lift_omega_one_opow_omega_add_two :
    Ordinal.lift.{u, 0} ((ω_ 1 : Ordinal.{0}) ^ (ω + 2)) = (ω_ 1 : Ordinal.{u}) ^ (ω + 2) := by
  have h1 : Ordinal.lift.{u, 0} (ω_ 1 : Ordinal.{0}) = (ω_ 1 : Ordinal.{u}) := by
    rw [Ordinal.lift_omega, Ordinal.lift_one]
  have hpow : ∀ n : ℕ, Ordinal.lift.{u, 0} ((ω_ 1 : Ordinal.{0}) ^ n) = (ω_ 1 : Ordinal.{u}) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Ordinal.lift_mul, ih, h1, pow_succ]
  have hsup : Ordinal.lift.{u, 0} (⨆ n : ℕ, (ω_ 1 : Ordinal.{0}) ^ n) =
      ⨆ n : ℕ, (ω_ 1 : Ordinal.{u}) ^ n := by
    have hle1 : ⨆ n : ℕ, (ω_ 1 : Ordinal.{u}) ^ n ≤
        Ordinal.lift.{u, 0} (⨆ n : ℕ, (ω_ 1 : Ordinal.{0}) ^ n) := by
      refine Ordinal.iSup_le fun n => ?_
      rw [← hpow n]
      exact Ordinal.lift_le.mpr (Ordinal.le_iSup (fun m : ℕ => (ω_ 1 : Ordinal.{0}) ^ m) n)
    obtain ⟨a, ha⟩ := Ordinal.mem_range_lift_of_le hle1
    refine le_antisymm ?_ hle1
    rw [← ha, Ordinal.lift_le]
    refine Ordinal.iSup_le fun n => Ordinal.lift_le.mp ?_
    rw [ha, hpow n]
    exact Ordinal.le_iSup (fun m : ℕ => (ω_ 1 : Ordinal.{u}) ^ m) n
  have h2₀ : (2 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) := by norm_num
  have h2₁ : (2 : Ordinal.{u}) = ((2 : ℕ) : Ordinal.{u}) := by norm_num
  rw [Ordinal.opow_add, h2₀, Ordinal.opow_natCast,
    ← Ordinal.iSup_pow_natCast (Ordinal.omega_pos 1), Ordinal.lift_mul, hsup, hpow 2]
  rw [Ordinal.opow_add, h2₁, Ordinal.opow_natCast,
    ← Ordinal.iSup_pow_natCast (Ordinal.omega_pos 1)]

private lemma hasPathOrIndep_of_zero
    (hbase : Erdos601.HasPathOrIndepSetOfType.{0} (ω_ 1 ^ (ω + 2))) :
    Erdos601.HasPathOrIndepSetOfType.{u} (ω_ 1 ^ (ω + 2)) := by
  intro G
  let β₀ : Ordinal.{0} := ω_ 1 ^ (ω + 2)
  let β₁ : Ordinal.{u} := ω_ 1 ^ (ω + 2)
  have hlift : Ordinal.lift.{u, 0} (typeLT β₀.ToType) =
      Ordinal.lift.{0, u} (typeLT β₁.ToType) := by
    rw [Ordinal.type_toType, Ordinal.type_toType, Ordinal.lift_uzero]
    exact lift_omega_one_opow_omega_add_two.{u}
  obtain ⟨r_iso⟩ := (Ordinal.lift_type_eq.{0, u, 0}
    (r := (· < · : β₀.ToType → β₀.ToType → Prop))
    (s := (· < · : β₁.ToType → β₁.ToType → Prop))).mp hlift
  rcases hbase (G.comap r_iso) with ⟨f, hf_inj, hf_adj⟩ | ⟨s₀, hs_indep, hs_type⟩
  · exact Or.inl ⟨fun n => r_iso (f n), r_iso.injective.comp hf_inj, hf_adj⟩
  · refine Or.inr ⟨r_iso '' s₀, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hs_indep hx hy (fun h => hxy (congrArg r_iso h))
    · let s₁ : Set β₁.ToType := r_iso '' s₀
      let sub_iso : (· < · : s₀ → s₀ → Prop) ≃r (· < · : s₁ → s₁ → Prop) :=
        { toEquiv := Equiv.Set.imageOfInjOn r_iso s₀ r_iso.injective.injOn
          map_rel_iff' := by
            intro a b
            exact r_iso.map_rel_iff }
      have hsub_lift := (Ordinal.lift_type_eq.{0, u, 0}
        (r := (· < · : s₀ → s₀ → Prop))
        (s := (· < · : s₁ → s₁ → Prop))).mpr ⟨sub_iso⟩
      change typeLT s₁ = β₁
      rw [← Ordinal.lift_uzero (typeLT s₁)]
      change Ordinal.lift.{0, u} (typeLT s₁) = β₁
      rw [← hsub_lift, hs_type]
      exact lift_omega_one_opow_omega_add_two.{u}

def H1 : Prop :=
  ∀ α : Ordinal.{0}, Order.IsSuccLimit α → α < ω_ 1 ^ (ω + 2) →
    Erdos601.HasPathOrIndepSetOfType α

def H2 : Prop :=
  ∀ G : SimpleGraph (ω_ 1 ^ (ω + 2)).ToType,
    (¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2)).ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) →
    (∀ α : Ordinal.{0}, Order.IsSuccLimit α → α < ω_ 1 ^ (ω + 2) →
      ∃ s : Set (ω_ 1 ^ (ω + 2)).ToType, G.IsIndepSet s ∧ typeLT s = α) →
    ∃ s : Set (ω_ 1 ^ (ω + 2)).ToType, G.IsIndepSet s ∧ typeLT s = ω_ 1 ^ (ω + 2)

theorem main : H1 → H2 → type_of% @Erdos601.erdos_601.variants.omega_1_omega_plus_2 := by
  intro h1 h2
  refine hasPathOrIndep_of_zero fun G₀ => ?_
  by_cases hp : ∃ f : ℕ → ((ω_ 1 : Ordinal.{0}) ^ (ω + 2)).ToType,
      Function.Injective f ∧ ∀ n, G₀.Adj (f n) (f (n + 1))
  · exact Or.inl hp
  · refine Or.inr (h2 G₀ hp fun α hlim hlt => ?_)
    exact indep_of_lt_of_no_path hlt G₀ hp (h1 α hlim hlt)

end OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1
