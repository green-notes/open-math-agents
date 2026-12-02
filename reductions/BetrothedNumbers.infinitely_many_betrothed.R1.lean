import FormalConjectures.Wikipedia.BetrothedNumbers

-- Reduction BetrothedNumbers.infinitely_many_betrothed.R1 of Infinitude of betrothed numbers conjecture.
-- Credit: @green-notes
-- Separates the bilinear determinant sufficiency criterion for unitary prime extensions (H1, provable), non-quasiperfectness of odd unitary prime extensions A*p (H2, provable), and unboundedness of determinant prime solutions (H3).

namespace OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ A B p q D : ℕ, 1 ≤ A → 1 ≤ B → 0 < D →
    p.Prime → q.Prime → ¬ p ∣ A → ¬ q ∣ B →
    (σ 1 A - A) * (σ 1 B - B) + D = A * B →
    D * p = B * (σ 1 B - 1) + (σ 1 B - B) * (σ 1 A - 1) →
    D * q = A * (σ 1 A - 1) + (σ 1 A - A) * (σ 1 B - 1) →
    BetrothedNumbers.IsBetrothed (A * p) (B * q)

def H2 : Prop :=
  ∀ A p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ A → ¬ BetrothedNumbers.IsBetrothed (A * p) (A * p)

def H3 : Prop :=
  ∀ N : ℕ, ∃ A B p q D : ℕ,
    N < A * p ∧ N < B * q ∧ 1 ≤ A ∧ 1 ≤ B ∧ 0 < D ∧
    p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ ¬ p ∣ A ∧ ¬ q ∣ B ∧
    (σ 1 A - A) * (σ 1 B - B) + D = A * B ∧
    D * p = B * (σ 1 B - 1) + (σ 1 B - B) * (σ 1 A - 1) ∧
    D * q = A * (σ 1 A - 1) + (σ 1 A - A) * (σ 1 B - 1)

theorem main : H1 → H2 → H3 → type_of% @BetrothedNumbers.infinitely_many_betrothed := by
  intro h1 h2 h3
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := (hfin.image Prod.fst).bddAbove
  obtain ⟨A, B, p, q, D, hNap, hNbq, hA, hB, hD, hp, hq, hp2, hpA, hqB, hdet, hdp, hdq⟩ := h3 N
  have hbet : BetrothedNumbers.IsBetrothed (A * p) (B * q) :=
    h1 A B p q D hA hB hD hp hq hpA hqB hdet hdp hdq
  rcases lt_trichotomy (A * p) (B * q) with hlt | heq | hgt
  · have hle : A * p ≤ N := hN ⟨(A * p, B * q), ⟨hlt, hbet⟩, rfl⟩
    omega
  · exact h2 A p hp hp2 hpA (heq ▸ hbet)
  · have hle : B * q ≤ N := hN ⟨(B * q, A * p), ⟨hgt, hbet.symm⟩, rfl⟩
    omega

end OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1
