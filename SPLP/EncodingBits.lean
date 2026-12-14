/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AffineEncoding

namespace SPLP.Encoding
noncomputable section

/-- Signed numerator plus positive denominator, with a bit for each zero
case and a sign bit. This is a concrete binary encoding bound. -/
def rationalBits (q : ℚ) : ℕ := q.num.natAbs.log2 + q.den.log2 + 3

theorem log2_le_of_le_two_pow {q L : ℕ} (h : q ≤ 2 ^ L) : q.log2 ≤ L := by
  by_cases hq : q = 0
  · simp [hq]
  have hlt : q < 2 ^ (L + 1) := h.trans_lt (by
    rw [pow_succ]
    have hp := Nat.two_pow_pos L
    omega)
  have hh := (Nat.log2_lt hq).mpr hlt
  omega

theorem log2_le_of_le_pow {q c a : ℕ} (h : q ≤ c ^ a) : q.log2 ≤ (c.log2 + 1) * a := by
  apply log2_le_of_le_two_pow
  calc
    q ≤ c ^ a := h
    _ ≤ (2 ^ (c.log2 + 1)) ^ a := Nat.pow_le_pow_left (Nat.lt_log2_self.le) a
    _ = _ := (pow_mul _ _ _).symm

theorem FractionBound.binary_encoding {x : ℝ} {H c a : ℕ}
    (hx : FractionBound x H) (hH : H ≤ c ^ a) :
    ∃ q : ℚ, (q : ℝ) = x ∧ rationalBits q ≤ 2 * (c.log2 + 1) * a + 3 := by
  obtain ⟨q, hq, hn, hd⟩ := hx.reduced
  refine ⟨q, hq, ?_⟩
  have hn' := log2_le_of_le_pow (hn.trans hH)
  have hd' := log2_le_of_le_pow (hd.trans hH)
  unfold rationalBits
  calc
    _ ≤ (c.log2 + 1) * a + (c.log2 + 1) * a + 3 := by omega
    _ = _ := by ring

/-- A direct uniform bound on the projection height. It implies the
claimed quadratic bit length whenever integer vertex height is at most c^d. -/
theorem projectionBound_le_pow {c d H : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) (hH : H ≤ c ^ d) :
    projectionBound d H ≤ c ^ (10 * d ^ 2) := by
  have hc1 : 1 ≤ c := by omega
  have hdim : d + 1 ≤ c ^ d := by
    exact (show d + 1 ≤ 2 ^ d by have h := Nat.lt_two_pow_self (n := d); omega).trans
      (Nat.pow_le_pow_left hc d)
  have htwod : d + 1 ≤ 2 * d := by omega
  have hfact : (d + 1).factorial ≤ c ^ (2 * d ^ 2) := by
    calc
      _ ≤ (d + 1) ^ (d + 1) := Nat.factorial_le_pow _
      _ ≤ (c ^ d) ^ (d + 1) := Nat.pow_le_pow_left hdim (d + 1)
      _ = c ^ (d * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hc1 (by nlinarith)
  have hentry : (d + 1) * H ^ 2 ≤ c ^ (3 * d) := by
    calc
      _ ≤ c ^ d * (c ^ d) ^ 2 := Nat.mul_le_mul hdim (Nat.pow_le_pow_left hH 2)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hpower : ((d + 1) * H ^ 2) ^ (d + 1) ≤ c ^ (6 * d ^ 2) := by
    calc
      _ ≤ (c ^ (3 * d)) ^ (d + 1) := Nat.pow_le_pow_left hentry (d + 1)
      _ = c ^ (3 * d * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hc1 (by nlinarith)
  have hminor : minorBound (d + 1) (d + 1) H ≤ c ^ (8 * d ^ 2) := by
    calc
      _ ≤ c ^ (2 * d ^ 2) * c ^ (6 * d ^ 2) := Nat.mul_le_mul hfact hpower
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc
    projectionBound d H ≤ c ^ d * c ^ d * c ^ (8 * d ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hdim hH) hminor
    _ = c ^ (d + d + 8 * d ^ 2) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hc1 (by nlinarith)

theorem affine_projection_binary_encoding {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {c H : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι) (hH : 1 ≤ H) (hHc : H ≤ c ^ Fintype.card ι)
    (p : κ → EuclideanSpace ℝ ι) (hint : ∀ j, IntegerVectorBound (p j) H) (hp : AffineIndependent ℝ p)
    (w : κ → ℝ) (hs : ∑ i, w i = 1) {y : EuclideanSpace ℝ ι}
    (hw : ∑ i, w i • p i = y) (hmin : ∀ v ∈ affineSpan ℝ (Set.range p), ‖y‖ ≤ ‖v‖) :
    (∀ i, ∃ q : ℚ, (q : ℝ) = w i ∧ rationalBits q ≤ 20 * (c.log2 + 1) * (Fintype.card ι) ^ 2 + 3) ∧
    (∀ j, ∃ q : ℚ, (q : ℝ) = y j ∧ rationalBits q ≤ 20 * (c.log2 + 1) * (Fintype.card ι) ^ 2 + 3) := by
  have h := affine_projection_of_integer_vertices p H hH hint hp w hs hw hmin
  have hbound := projectionBound_le_pow hc hd hHc
  have he : 2 * (c.log2 + 1) * (10 * Fintype.card ι ^ 2) + 3 =
      20 * (c.log2 + 1) * Fintype.card ι ^ 2 + 3 := by ring
  constructor
  · intro i
    simpa only [he] using (h.1.coordinate i).binary_encoding hbound
  · intro j
    simpa only [he] using (h.2.coordinate j).binary_encoding hbound

end
end SPLP.Encoding
