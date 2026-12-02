import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Step Schinzel.schinzel_conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Schinzel.schinzel_conjecture.R1.H2.R1.H2.R1
-- Credit: @green-notes

/-!
Step Schinzel.schinzel_conjecture.R1.H2.R1.H2.R1.H1:
Unpacks BunyakovskyCondition, reduces SchinzelCondition witnesses modulo p,
derives a uniform positivity threshold from positive leading coefficients,
and translates positive prime evaluations at arbitrarily large n into Infinite.
-/

open Polynomial

namespace SchinzelTail

lemma pos_of_large (f : ℤ[X]) (hdeg : 1 ≤ f.natDegree) (hlc : 0 < f.leadingCoeff) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
  set d := f.natDegree
  set B : ℤ := ∑ i ∈ Finset.range d, |f.coeff i|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B.toNat + 1, fun n hn => ?_⟩
  have hn1 : (1 : ℤ) ≤ n := by omega
  have hnB : B < f.leadingCoeff * (n : ℤ) := by
    have h1 : B < (n : ℤ) := by omega
    nlinarith
  have hpow_pos : (0 : ℤ) < (n : ℤ) ^ (d - 1) := by positivity
  have heval : f.eval (n : ℤ) =
      (∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i) + f.leadingCoeff * (n : ℤ) ^ d := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  have hsum_le : -B * (n : ℤ) ^ (d - 1) ≤ ∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hid : i ≤ d - 1 := by
      rw [Finset.mem_range] at hi
      omega
    have hpow : (n : ℤ) ^ i ≤ (n : ℤ) ^ (d - 1) := pow_le_pow_right₀ hn1 hid
    have h1 : -(f.coeff i * (n : ℤ) ^ i) ≤ |f.coeff i| * (n : ℤ) ^ (d - 1) := by
      calc -(f.coeff i * (n : ℤ) ^ i)
          ≤ |f.coeff i * (n : ℤ) ^ i| := neg_le_abs _
        _ = |f.coeff i| * |(n : ℤ) ^ i| := abs_mul _ _
        _ = |f.coeff i| * (n : ℤ) ^ i := by
            rw [abs_of_nonneg (pow_nonneg (Int.natCast_nonneg n) i)]
        _ ≤ |f.coeff i| * (n : ℤ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    linarith
  have hd : (n : ℤ) ^ d = (n : ℤ) * (n : ℤ) ^ (d - 1) := by
    have : d = 1 + (d - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  rw [heval, hd]
  nlinarith

lemma uniform_pos (fs : Finset ℤ[X])
    (hfs : ∀ f ∈ fs, 1 ≤ f.natDegree ∧ 0 < f.leadingCoeff) :
    ∃ M : ℕ, ∀ f ∈ fs, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
  classical
  choose M hM using fun f (hf : f ∈ fs) => pos_of_large f (hfs f hf).1 (hfs f hf).2
  refine ⟨fs.attach.sup (fun x => M x.1 x.2), fun f hf n hn => ?_⟩
  exact hM f hf n (le_trans (Finset.le_sup (f := fun x : {x // x ∈ fs} => M x.1 x.2)
    (Finset.mem_attach fs ⟨f, hf⟩)) hn)

end SchinzelTail

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro hH2 fs hB hS hcard
  have hB' : ∀ f ∈ fs, 1 ≤ f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    obtain ⟨hdeg, hirr, hlc⟩ := hB f hf
    have hdeg' : 1 ≤ f.natDegree := by
      rw [Polynomial.degree_eq_natDegree hirr.ne_zero] at hdeg
      exact_mod_cast hdeg
    exact ⟨hdeg', hirr, hlc⟩
  have hS' : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ) := by
    intro p hp
    obtain ⟨n, hn⟩ := hS p hp
    refine ⟨n % p, Nat.mod_lt n hp.pos, fun f hf hdvd => ?_⟩
    apply hn f hf
    have hdiv : (p : ℤ) ∣ (n : ℤ) - ((n % p : ℕ) : ℤ) := by
      have hdm : (p : ℤ) * ((n / p : ℕ) : ℤ) + ((n % p : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.div_add_mod n p
      exact ⟨((n / p : ℕ) : ℤ), by linarith⟩
    have hsub := dvd_trans hdiv (Polynomial.sub_dvd_eval_sub (n : ℤ) ((n % p : ℕ) : ℤ) f)
    have hadd := dvd_add hsub hdvd
    simpa using hadd
  obtain ⟨M, hM⟩ := SchinzelTail.uniform_pos fs fun f hf => ⟨(hB' f hf).1, (hB' f hf).2.2⟩
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hnp⟩ := hH2 fs hB' hS' hcard ⟨M, hM⟩ (max (N + 1) M)
  refine ⟨n, ?_, ?_⟩
  · intro f hf
    obtain ⟨p, hp, hfp⟩ := hnp f hf
    simpa [hfp] using hp
  · omega
