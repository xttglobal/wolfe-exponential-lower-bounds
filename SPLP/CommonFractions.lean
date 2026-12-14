/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RationalHeight

namespace SPLP.Encoding
noncomputable section

def CommonFractionBound {κ : Type} (x : κ → ℝ) (H : ℕ) : Prop :=
  ∃ a : κ → ℤ, ∃ d : ℕ, 0 < d ∧ d ≤ H ∧ ∀ i, (a i).natAbs ≤ H ∧ x i = (a i : ℝ) / d

theorem CommonFractionBound.mono {κ : Type} {x : κ → ℝ} {H K : ℕ}
    (hx : CommonFractionBound x H) (hHK : H ≤ K) : CommonFractionBound x K := by
  obtain ⟨a, d, hd, hdH, h⟩ := hx
  exact ⟨a, d, hd, hdH.trans hHK, fun i => ⟨(h i).1.trans hHK, (h i).2⟩⟩

theorem CommonFractionBound.coordinate {κ : Type} {x : κ → ℝ} {H : ℕ}
    (hx : CommonFractionBound x H) (i : κ) : FractionBound (x i) H := by
  obtain ⟨a, d, hd, hdH, h⟩ := hx
  exact ⟨a i, d, hd, (h i).1, hdH, (h i).2⟩

theorem CommonFractionBound.of_pos_int_den {κ : Type} (a : κ → ℤ) (d : ℤ) (hd : 0 < d)
    {H : ℕ} (ha : ∀ i, (a i).natAbs ≤ H) (hdH : d.natAbs ≤ H) :
    CommonFractionBound (fun i => (a i : ℝ) / d) H := by
  have hcast : (d.natAbs : ℝ) = (d : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hd.le)
    simpa only [Int.cast_natCast] using h
  exact ⟨a, d.natAbs, Int.natAbs_pos.mpr hd.ne', hdH, fun i => ⟨ha i, by rw [hcast]⟩⟩

/-- Positive-sum normalization cancels the common determinant denominator.
Only the dimension factor enters the new denominator bound. -/
theorem CommonFractionBound.normalization_data {κ : Type} [Fintype κ] {x : κ → ℝ} {H : ℕ}
    (hx : CommonFractionBound x H) (hs : 0 < ∑ i, x i) :
    ∃ a : κ → ℤ, ∃ L : ℤ, 0 < L ∧ L.natAbs ≤ Fintype.card κ * H ∧
      ∀ i, (a i).natAbs ≤ H ∧ x i / (∑ j, x j) = (a i : ℝ) / L := by
  obtain ⟨a, d, hd, hdH, h⟩ := hx
  have hsum : (∑ i, x i) = ((∑ i, a i : ℤ) : ℝ) / d := by
    simp only [funext (fun i => (h i).2), ← Finset.sum_div, Int.cast_sum]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have haR : (0 : ℝ) < ((∑ i, a i : ℤ) : ℝ) := by
    rw [hsum] at hs
    exact (div_pos_iff_of_pos_right hdR).mp hs
  have hapos : (0 : ℤ) < ∑ i, a i := by exact_mod_cast haR
  have hden : (∑ i, a i).natAbs ≤ Fintype.card κ * H := by
    calc
      _ ≤ ∑ i, (a i).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _i : κ, H := Finset.sum_le_sum (fun i _ => (h i).1)
      _ = _ := by simp
  have heq : (fun i => x i / (∑ j, x j)) = fun i => (a i : ℝ) / ((∑ j, a j : ℤ) : ℝ) := by
    funext i
    rw [(h i).2, hsum]
    field_simp
  exact ⟨a, ∑ i, a i, hapos, hden, fun i => ⟨(h i).1, congrFun heq i⟩⟩

theorem CommonFractionBound.normalize {κ : Type} [Fintype κ] {x : κ → ℝ} {H : ℕ}
    (hx : CommonFractionBound x H) (hs : 0 < ∑ i, x i) :
    CommonFractionBound (fun i => x i / (∑ j, x j)) (Fintype.card κ * H) := by
  obtain ⟨a, L, hL, hLH, h⟩ := hx.normalization_data hs
  rw [funext (fun i => (h i).2)]
  apply CommonFractionBound.of_pos_int_den a L hL _ hLH
  intro i
  have hc : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨i⟩
  exact (h i).1.trans (by nlinarith)

theorem CommonFractionBound.normalize_linearImage {ι κ : Type} [Fintype κ]
    {x : κ → ℝ} {H K : ℕ} (hx : CommonFractionBound x K) (hs : 0 < ∑ i, x i)
    (A : ι → κ → ℤ) (hH : 1 ≤ H) (hA : ∀ i j, (A i j).natAbs ≤ H) :
    CommonFractionBound (fun i => ∑ j, (A i j : ℝ) * (x j / (∑ k, x k)))
      (Fintype.card κ * H * K) := by
  obtain ⟨a, L, hL, hLK, h⟩ := hx.normalization_data hs
  have heq (i : ι) : (∑ j, (A i j : ℝ) * (x j / (∑ k, x k))) =
      ((∑ j, A i j * a j : ℤ) : ℝ) / L := by
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [(h j).2, mul_div_assoc]
  rw [funext heq]
  apply CommonFractionBound.of_pos_int_den _ L hL
  · intro i
    calc
      _ ≤ ∑ j, (A i j * a j).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _j : κ, H * K := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [Int.natAbs_mul] using Nat.mul_le_mul (hA i j) (h j).1
      _ = _ := by simp [mul_assoc]
  · apply hLK.trans
    simpa only [mul_one] using Nat.mul_le_mul_right K (Nat.mul_le_mul_left (Fintype.card κ) hH)

/-- The exact ratio bound uses cancellation of the current coefficient's
denominator; a generic division estimate would lose an unnecessary factor. -/
theorem FractionBound.ratio {x y : ℝ} {H : ℕ}
    (hx : FractionBound x H) (hy : FractionBound y H) (hxy : x - y ≠ 0) :
    FractionBound (x / (x - y)) (2 * H ^ 2) := by
  obtain ⟨a, d, hd, ha, hdH, rfl⟩ := hx
  obtain ⟨b, e, he, hb, heH, rfl⟩ := hy
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hn : a * e - b * d ≠ 0 := by
    intro h
    apply hxy
    have hr : (a : ℝ) * e - (b : ℝ) * d = 0 := by exact_mod_cast h
    field_simp
    linarith
  have hnum : (a * e).natAbs ≤ 2 * H ^ 2 := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    nlinarith [Nat.mul_le_mul ha heH]
  have hden : (a * e - b * d).natAbs ≤ 2 * H ^ 2 := by
    have h := Int.natAbs_sub_le (a * e) (b * d)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    nlinarith [Nat.mul_le_mul ha heH, Nat.mul_le_mul hb hdH]
  have h := fractionBound_of_int_den (a * e) (a * e - b * d) hn hnum hden
  convert h using 1
  push_cast
  field_simp

/-- One mixed correction preserves a common denominator. The bound is a
fixed polynomial in the two projection bounds and the ratio bound. -/
theorem CommonFractionBound.mix {κ : Type} {x y : κ → ℝ} {θ : ℝ} {H K T : ℕ}
    (hx : CommonFractionBound x H) (hy : CommonFractionBound y K) (hθ : FractionBound θ T) :
    CommonFractionBound (fun i => (1 - θ) * x i + θ * y i) (3 * T * H * K) := by
  obtain ⟨a, d, hd, hdH, ha⟩ := hx
  obtain ⟨b, e, he, heK, hb⟩ := hy
  obtain ⟨t, q, hq, ht, hqT, rfl⟩ := hθ
  refine ⟨fun i => (q - t) * a i * e + t * b i * d, q * d * e,
    Nat.mul_pos (Nat.mul_pos hq hd) he, ?_, ?_⟩
  · have h := Nat.mul_le_mul (Nat.mul_le_mul hqT hdH) heK
    calc
      _ ≤ T * H * K := h
      _ ≤ 3 * (T * H * K) := by omega
      _ = _ := by ring
  · intro i
    constructor
    · have hsub : ((q : ℤ) - t).natAbs ≤ 2 * T := by
        have h := Int.natAbs_sub_le (q : ℤ) t
        simp only [Int.natAbs_natCast] at h
        omega
      have hsum := Int.natAbs_add_le (((q : ℤ) - t) * a i * e) (t * b i * d)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hsum
      have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hsub (ha i).1) heK
      have h₂ := Nat.mul_le_mul (Nat.mul_le_mul ht (hb i).1) hdH
      nlinarith
    · dsimp only
      rw [(ha i).2, (hb i).2]
      push_cast
      field_simp

/-- Integer linear combinations preserve the common denominator. Summing
over coordinates costs a dimension factor, not an exponent of the bound. -/
theorem CommonFractionBound.linearImage {ι κ : Type} [Fintype κ] [Nonempty κ]
    {x : κ → ℝ} {H K : ℕ} (hx : CommonFractionBound x K)
    (A : ι → κ → ℤ) (hH : 1 ≤ H) (hA : ∀ i j, (A i j).natAbs ≤ H) :
    CommonFractionBound (fun i => ∑ j, (A i j : ℝ) * x j) (Fintype.card κ * H * K) := by
  obtain ⟨a, d, hd, hdK, ha⟩ := hx
  have hc : 1 ≤ Fintype.card κ := Fintype.card_pos
  refine ⟨fun i => ∑ j, A i j * a j, d, hd, ?_, ?_⟩
  · exact hdK.trans (by nlinarith [Nat.mul_le_mul hc hH])
  · intro i
    constructor
    · calc
        _ ≤ ∑ j, (A i j * a j).natAbs := Int.natAbs_sum_le _ _
        _ ≤ ∑ _j : κ, H * K := by
          apply Finset.sum_le_sum
          intro j _
          simpa only [Int.natAbs_mul] using Nat.mul_le_mul (hA i j) (ha j).1
        _ = _ := by simp [mul_assoc]
    · dsimp only
      simp only [funext (fun j => (ha j).2), Int.cast_sum, Int.cast_mul, mul_div_assoc,
        Finset.sum_div]

theorem CommonFractionBound.dotProduct {κ : Type} [Fintype κ] [Nonempty κ]
    {x y : κ → ℝ} {H K : ℕ} (hx : CommonFractionBound x H) (hy : CommonFractionBound y K) :
    FractionBound (∑ i, x i * y i) (Fintype.card κ * H * K) := by
  obtain ⟨a, d, hd, hdH, ha⟩ := hx
  obtain ⟨b, e, he, heK, hb⟩ := hy
  have hc : 1 ≤ Fintype.card κ := Fintype.card_pos
  refine ⟨∑ i, a i * b i, d * e, Nat.mul_pos hd he, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, (a i * b i).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _i : κ, H * K := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Int.natAbs_mul] using Nat.mul_le_mul (ha i).1 (hb i).1
      _ = _ := by simp [mul_assoc]
  · apply (Nat.mul_le_mul hdH heK).trans
    simpa only [one_mul, mul_assoc] using Nat.mul_le_mul_right (H * K) hc
  · simp only [funext (fun i => (ha i).2), funext (fun i => (hb i).2), Int.cast_sum,
      Int.cast_mul, Nat.cast_mul, div_mul_div_comm, Finset.sum_div]

end
end SPLP.Encoding
