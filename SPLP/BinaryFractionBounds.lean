/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.EncodingBits

namespace SPLP.Encoding
noncomputable section

theorem FractionBound.mul_two_pow {x y : ℝ} {a b : ℕ}
    (hx : FractionBound x (2^a)) (hy : FractionBound y (2^b)) :
    FractionBound (x*y) (2^(a+b)) := by simpa only [pow_add] using hx.mul hy

theorem FractionBound.add_two_pow {x y : ℝ} {a b : ℕ}
    (hx : FractionBound x (2^a)) (hy : FractionBound y (2^b)) :
    FractionBound (x+y) (2^(a+b+1)) := by
  convert hx.add hy using 1
  rw [pow_add,pow_add]
  ring

theorem FractionBound.sub_two_pow {x y : ℝ} {a b : ℕ}
    (hx : FractionBound x (2^a)) (hy : FractionBound y (2^b)) :
    FractionBound (x-y) (2^(a+b+1)) := by simpa only [sub_eq_add_neg] using hx.add_two_pow hy.neg

theorem FractionBound.div_two_pow {x y : ℝ} {a b : ℕ}
    (hx : FractionBound x (2^a)) (hy : FractionBound y (2^b)) (hy0 : y ≠ 0) :
    FractionBound (x/y) (2^(a+b)) := by simpa only [pow_add] using hx.div hy hy0

theorem FractionBound.mono_two_pow {x : ℝ} {a b : ℕ} (hx : FractionBound x (2^a)) (hab : a ≤ b) :
    FractionBound x (2^b) := hx.mono (Nat.pow_le_pow_right (by decide) hab)

theorem FractionBound.nat_two_pow (n a : ℕ) (hn : n ≤ 2^a) : FractionBound (n : ℝ) (2^a) := by
  simpa only [Int.cast_natCast] using FractionBound.integer (n : ℤ)
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by simpa only [Int.natAbs_natCast] using hn)

theorem FractionBound.bits_two_pow {x : ℝ} {a : ℕ} (hx : FractionBound x (2^a)) :
    ∃ q : ℚ, (q : ℝ) = x ∧ rationalBits q ≤ 4*a+3 := by
  simpa only [Nat.log2_two,show 2*(1+1)=4 from rfl,Nat.mul_assoc] using hx.binary_encoding (le_refl (2^a))

end
end SPLP.Encoding
