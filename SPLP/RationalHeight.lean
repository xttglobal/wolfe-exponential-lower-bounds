/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic

namespace SPLP.Encoding
noncomputable section

/-- A real number has an integer fraction representation with numerator
and positive denominator bounded by `H`. Reduction can only improve it. -/
def FractionBound (x : ℝ) (H : ℕ) : Prop :=
  ∃ a : ℤ, ∃ d : ℕ, 0 < d ∧ a.natAbs ≤ H ∧ d ≤ H ∧ x = (a : ℝ) / d

theorem FractionBound.mono {x : ℝ} {H K : ℕ} (hx : FractionBound x H) (hHK : H ≤ K) :
    FractionBound x K := by
  obtain ⟨a, d, hd, ha, hdH, rfl⟩ := hx
  exact ⟨a, d, hd, ha.trans hHK, hdH.trans hHK, rfl⟩

/-- Explicit fraction bounds imply bounds on the canonical reduced rational
numerator and denominator, so they really control binary encoding length. -/
theorem FractionBound.reduced {x : ℝ} {H : ℕ} (hx : FractionBound x H) :
    ∃ q : ℚ, (q : ℝ) = x ∧ q.num.natAbs ≤ H ∧ q.den ≤ H := by
  obtain ⟨a, d, hd, ha, hdH, rfl⟩ := hx
  let q := Rat.divInt a d
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨m, hm, ham, hdm⟩ := Rat.divInt_num_den hd0 (show Rat.divInt a d = q from rfl)
  have hmpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hnum : q.num.natAbs ≤ a.natAbs := by
    rw [ham, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ hmpos
  have hden : q.den ≤ d := by
    have heq := congrArg Int.natAbs hdm
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at heq
    rw [heq]
    exact Nat.le_mul_of_pos_right _ hmpos
  refine ⟨q, ?_, hnum.trans ha, hden.trans hdH⟩
  change ((Rat.divInt a (d : ℤ) : ℚ) : ℝ) = _
  rw [Rat.cast_divInt, Int.cast_natCast]

theorem FractionBound.integer (a : ℤ) {H : ℕ} (hH : 1 ≤ H) (ha : a.natAbs ≤ H) :
    FractionBound (a : ℝ) H :=
  ⟨a, 1, by omega, ha, hH, by simp⟩

theorem FractionBound.neg {x : ℝ} {H : ℕ} (hx : FractionBound x H) : FractionBound (-x) H := by
  obtain ⟨a, d, hd, ha, hdH, rfl⟩ := hx
  exact ⟨-a, d, hd, by simpa using ha, hdH, by push_cast; ring⟩

theorem FractionBound.add {x y : ℝ} {H K : ℕ}
    (hx : FractionBound x H) (hy : FractionBound y K) : FractionBound (x + y) (2 * H * K) := by
  obtain ⟨a, d, hd, ha, hdH, rfl⟩ := hx
  obtain ⟨b, e, he, hb, heK, rfl⟩ := hy
  refine ⟨a * e + b * d, d * e, Nat.mul_pos hd he, ?_, ?_, ?_⟩
  · have hn := Int.natAbs_add_le (a * e) (b * d)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hn
    nlinarith [Nat.mul_le_mul ha heK, Nat.mul_le_mul hb hdH]
  · nlinarith [Nat.mul_le_mul hdH heK]
  · push_cast
    rw [div_add_div _ _ (by positivity : (d : ℝ) ≠ 0) (by positivity : (e : ℝ) ≠ 0)]
    ring

theorem FractionBound.sub {x y : ℝ} {H K : ℕ}
    (hx : FractionBound x H) (hy : FractionBound y K) : FractionBound (x - y) (2 * H * K) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem FractionBound.mul {x y : ℝ} {H K : ℕ}
    (hx : FractionBound x H) (hy : FractionBound y K) : FractionBound (x * y) (H * K) := by
  obtain ⟨a, d, hd, ha, hdH, rfl⟩ := hx
  obtain ⟨b, e, he, hb, heK, rfl⟩ := hy
  refine ⟨a * b, d * e, Nat.mul_pos hd he, ?_, Nat.mul_le_mul hdH heK, ?_⟩
  · simpa only [Int.natAbs_mul] using Nat.mul_le_mul ha hb
  · push_cast
    exact div_mul_div_comm _ _ _ _

/-- A nonzero integer denominator can be made positive without increasing
either bound, which handles Cramer fractions and signed ratio denominators. -/
theorem fractionBound_of_int_den (a d : ℤ) (hd : d ≠ 0) {H : ℕ}
    (ha : a.natAbs ≤ H) (hdH : d.natAbs ≤ H) : FractionBound ((a : ℝ) / d) H := by
  refine ⟨a * d.sign, d.natAbs, Int.natAbs_pos.mpr hd, ?_, hdH, ?_⟩
  · simpa only [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hd, mul_one] using ha
  · have hsign : (d.sign : ℝ) * (d : ℝ) = (d.natAbs : ℝ) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_self d)
      simpa only [Int.cast_mul, Int.cast_natCast] using h
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    have hda : (d.natAbs : ℝ) ≠ 0 := by exact_mod_cast (Int.natAbs_pos.mpr hd).ne'
    push_cast
    apply (div_eq_div_iff hd0 hda).mpr
    rw [← hsign]
    ring

theorem FractionBound.inv {x : ℝ} {H : ℕ} (hx : FractionBound x H) (hx0 : x ≠ 0) :
    FractionBound x⁻¹ H := by
  obtain ⟨a, d, hd, ha, hdH, rfl⟩ := hx
  have ha0 : a ≠ 0 := by intro h; subst a; simp at hx0
  have h := fractionBound_of_int_den (d : ℤ) a ha0 (by simpa using hdH) ha
  simpa using h

theorem FractionBound.div {x y : ℝ} {H K : ℕ}
    (hx : FractionBound x H) (hy : FractionBound y K) (hy0 : y ≠ 0) : FractionBound (x / y) (H * K) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hy0)

end
end SPLP.Encoding
