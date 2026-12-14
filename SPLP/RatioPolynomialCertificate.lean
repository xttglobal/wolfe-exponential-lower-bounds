/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalHeight
import Mathlib.Tactic

namespace SPLP.RatioCertificate
open Encoding

/-- Sparse integer monomials; the list of indices denotes a product. -/
def evalTerms : List (ℤ × List ℕ) → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | (a,is)::ts, w => a * (is.map w).prod + evalTerms ts w

def evalPolynomial (constant : ℤ) (terms : List (ℤ × List ℕ)) (w : ℕ → ℤ) : ℤ :=
  constant + evalTerms terms w

theorem binary_sq {w : ℕ → ℤ} (hw : ∀ i, w i = 0 ∨ w i = 1) (i : ℕ) :
    w i ^ 2 = w i := by
  rcases hw i with h | h <;> simp [h]

theorem evalTerms_nonpos (terms : List (ℤ × List ℕ)) (w : ℕ → ℤ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ t ∈ terms, t.1 ≤ 0) : evalTerms terms w ≤ 0 := by
  induction terms with
  | nil => exact le_rfl
  | cons t ts ih =>
    have hp : 0 ≤ (t.2.map w).prod := List.prod_nonneg (by
      intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact hw i)
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (hc t (by simp)) hp)
      (ih (fun s hs => hc s (by simp [hs])))

/-- A sign check of the finitely many coefficients bounds every Boolean
valuation simultaneously. No enumeration of the bit vectors is needed. -/
theorem evalPolynomial_le_constant (constant : ℤ) (terms : List (ℤ × List ℕ))
    (w : ℕ → ℤ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ t ∈ terms, t.1 ≤ 0) :
    evalPolynomial constant terms w ≤ constant := by
  have := evalTerms_nonpos terms w hw hc
  unfold evalPolynomial
  omega

/-- In [0,1], a positive denominator bound also bounds the numerator.
Reduction to lowest terms is provided by the existing rational-height API. -/
theorem fractionBound_of_int_ratio {x : ℝ} (n d : ℤ) {H : ℕ}
    (hd : 0 < d) (hdH : d ≤ H) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : x = (n : ℝ)/d) : FractionBound x H := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) ≤ n := by
    rw [hx] at hx0
    simpa only [zero_mul] using (le_div_iff₀ hdR).mp hx0
  have hn : 0 ≤ n := by exact_mod_cast hnR
  have hndR : (n : ℝ) ≤ d := by
    rw [hx] at hx1
    exact (div_le_one hdR).mp hx1
  have hnd : n ≤ d := by exact_mod_cast hndR
  have ha : n.natAbs ≤ H := by
    have h : (n.natAbs : ℤ) ≤ H := by
      rw [Int.natAbs_of_nonneg hn]
      exact hnd.trans hdH
    exact_mod_cast h
  have hb : d.natAbs ≤ H := by
    have h : (d.natAbs : ℤ) ≤ H := by rwa [Int.natAbs_of_nonneg hd.le]
    exact_mod_cast h
  have hcast : (d.natAbs : ℝ) = d := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hd.le)
    simpa only [Int.cast_natCast] using h
  exact ⟨n,d.natAbs,Int.natAbs_pos.mpr hd.ne',ha,hb,by rwa [hcast]⟩

theorem polynomial_ratio_bound {x : ℝ} (n constant : ℤ)
    (terms : List (ℤ × List ℕ)) (w : ℕ → ℤ) {H : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ t ∈ terms, t.1 ≤ 0)
    (hd : 0 < evalPolynomial constant terms w) (hH : constant ≤ H)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : x = (n : ℝ)/(evalPolynomial constant terms w : ℝ)) : FractionBound x H :=
  fractionBound_of_int_ratio n _ hd
    ((evalPolynomial_le_constant constant terms w hw hc).trans hH) hx0 hx1 hx

/-- The experiment's maximum component length, distinct from the total
signed encoding length used in the asymptotic theorem. -/
def componentBits (q : ℚ) : ℕ := max q.num.natAbs.log2 q.den.log2 + 1

theorem componentBits_of_fractionBound {x : ℝ} {H B : ℕ}
    (hx : FractionBound x H) (hH : H < 2^B) :
    ∃ q : ℚ, (q : ℝ) = x ∧ componentBits q ≤ B := by
  obtain ⟨q,hq,hn,hd⟩ := hx.reduced
  have hB : 0 < B := by
    by_contra hh
    have hzero : B = 0 := by omega
    simp only [hzero,pow_zero] at hH
    have := q.den_pos
    omega
  have hnum : q.num.natAbs.log2 < B := by
    by_cases hz : q.num.natAbs = 0
    · simpa [hz] using hB
    · exact (Nat.log2_lt hz).mpr (hn.trans_lt hH)
  have hden := (Nat.log2_lt q.den_ne_zero).mpr (hd.trans_lt hH)
  refine ⟨q,hq,?_⟩
  unfold componentBits
  omega

end SPLP.RatioCertificate
