/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.GradientEncoding
import SPLP.AffineEncoding

namespace SPLP.Encoding
noncomputable section

theorem leastSquares_scale_iff {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    (p : κ → E) (b : E) (u : κ → ℝ) {D : ℝ} (hD : D ≠ 0) :
    (∀ w : κ → ℝ, ‖(∑ i, u i • (D • p i)) - D • b‖ ≤ ‖(∑ i, w i • (D • p i)) - D • b‖) ↔
    (∀ w : κ → ℝ, ‖(∑ i, u i • p i) - b‖ ≤ ‖(∑ i, w i • p i) - b‖) := by
  have he (w : κ → ℝ) : (∑ i, w i • (D • p i)) - D • b = D • ((∑ i, w i • p i) - b) := by
    simp only [smul_sub, Finset.smul_sum, smul_smul, mul_comm]
  simp only [he, norm_smul, Real.norm_eq_abs, mul_le_mul_iff_right₀ (abs_pos.mpr hD)]

theorem rational_leastSquares_common {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℤ) (b : ι → ℤ) {D H : ℕ} (hD : 0 < D)
    (hp : LinearIndependent ℝ (intColumns A))
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H)
    (u : κ → ℝ) (hmin : ∀ w : κ → ℝ,
      ‖(∑ i, u i • ((D : ℝ)⁻¹ • intColumns A i)) - (D : ℝ)⁻¹ • intVector b‖ ≤
      ‖(∑ i, w i • ((D : ℝ)⁻¹ • intColumns A i)) - (D : ℝ)⁻¹ • intVector b‖) :
    CommonFractionBound u (minorBound (Fintype.card ι) (Fintype.card κ) H) := by
  apply integer_leastSquares_common A b H hp hA hb u
  exact (leastSquares_scale_iff (intColumns A) (intVector b) u (by positivity : (D : ℝ)⁻¹ ≠ 0)).mp hmin

/-- Integer numerator data for a rational matrix and target with common
positive denominator. The equalities refer to the actual input coordinates. -/
def CommonIntegerInput {ι κ : Type} [Fintype ι]
    (V : κ → EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) (D H : ℕ) : Prop :=
  ∃ A : Matrix ι κ ℤ, ∃ t : ι → ℤ,
    (∀ i j, (A i j).natAbs ≤ H ∧ (A i j : ℝ) = (D : ℝ) * V j i) ∧
    (∀ i, (t i).natAbs ≤ H ∧ (t i : ℝ) = (D : ℝ) * b i)

/-- Full input-minor estimate in the section's full-column-rank setting.
The bounded coordinates are the least-squares coefficient vector u, as in
the manuscript's normal system. Every nonempty subset and every unscaled
gradient (including columns outside that subset) is covered. -/
theorem input_minor_bounds {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (V : κ → EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) {D H : ℕ}
    (hD : 0 < D) (hH : 1 ≤ H) (hp : LinearIndependent ℝ V)
    (hint : CommonIntegerInput V b D H) (S : Finset κ) (hS : S.Nonempty)
    (u : S → ℝ) (hmin : ∀ w : S → ℝ,
      ‖(∑ i, u i • V i.val) - b‖ ≤ ‖(∑ i, w i • V i.val) - b‖) :
    CommonFractionBound u (minorBound (Fintype.card ι) (Fintype.card κ) H) ∧
    (∀ i, |u i| ≤ (minorBound (Fintype.card ι) (Fintype.card κ) H : ℝ)) ∧
    (∀ j, inner ℝ (V j) ((∑ i, u i • V i.val) - b) ≠ 0 →
      1 / ((D : ℝ) ^ 2 * minorBound (Fintype.card ι) (Fintype.card κ) H) ≤
        |inner ℝ (V j) ((∑ i, u i • V i.val) - b)|) := by
  obtain ⟨A, t, hA, ht⟩ := hint
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  have hcols : intColumns A = fun j => (D : ℝ) • V j := by
    funext j
    ext i
    exact (hA i j).2
  have htarget : intVector t = (D : ℝ) • b := by
    ext i
    exact (ht i).2
  have hpA : LinearIndependent ℝ (intColumns A) := by
    rw [hcols]
    have hh := hp.units_smul (fun _ => Units.mk0 (D : ℝ) hD0)
    change LinearIndependent ℝ (fun j => (D : ℝ) • V j) at hh
    exact hh
  let AS : Matrix ι S ℤ := fun i j => A i j.val
  have hcolS : intColumns AS = fun j : S => (D : ℝ) • V j.val := by
    funext j
    exact congrFun hcols j.val
  have hscaled : (fun j : S => (D : ℝ)⁻¹ • intColumns AS j) = fun j : S => V j.val := by
    rw [hcolS]
    funext j
    simp [smul_smul, hD0]
  have hscaledTarget : (D : ℝ)⁻¹ • intVector t = b := by simp [htarget, smul_smul, hD0]
  have hminS : ∀ w : S → ℝ,
      ‖(∑ i, u i • ((D : ℝ)⁻¹ • intColumns AS i)) - (D : ℝ)⁻¹ • intVector t‖ ≤
      ‖(∑ i, w i • ((D : ℝ)⁻¹ • intColumns AS i)) - (D : ℝ)⁻¹ • intVector t‖ := by
    simpa only [show ∀ j : S, (D : ℝ)⁻¹ • intColumns AS j = V j.val from congrFun hscaled,
      hscaledTarget] using hmin
  have hu := rational_leastSquares_common AS t hD
    (hpA.comp (fun j : S => j.val) Subtype.val_injective)
    (fun i j => (hA i j.val).1) (fun i => (ht i).1) u hminS
  have hn : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨hS.choose⟩
  have hm : 1 ≤ Fintype.card ι := by
    have hh := hp.fintype_card_le_finrank
    rw [finrank_euclideanSpace] at hh
    omega
  have hK : 1 ≤ Fintype.card ι * H ^ 2 := by
    simpa only [one_mul] using Nat.mul_le_mul hm (one_le_pow₀ hH (n := 2))
  have hsize : Fintype.card S ≤ Fintype.card κ := by
    simpa only [Fintype.card_coe, Finset.card_univ] using Finset.card_le_card (Finset.subset_univ S)
  have huB := hu.mono (minor_bound_mono hsize hK)
  refine ⟨huB, fun i => (huB.coordinate i).abs_le, ?_⟩
  intro j hj
  have hcolj : (D : ℝ)⁻¹ • intVector (fun i => A i j) = V j := by
    change (D : ℝ)⁻¹ • intColumns A j = V j
    rw [hcols]
    simp [smul_smul, hD0]
  have hg := huB.gradient_nonzero_lower AS t (fun i => A i j) hD
  simpa only [minorBound, hcolj, show ∀ j : S, (D : ℝ)⁻¹ • intColumns AS j = V j.val from congrFun hscaled,
    hscaledTarget] using hg (by simpa only [hcolj,
      show ∀ j : S, (D : ℝ)⁻¹ • intColumns AS j = V j.val from congrFun hscaled, hscaledTarget] using hj)

/-- The printed estimate also allows an arbitrary real height bound H.
Integrality lets us round H down, without enlarging the claimed bound B. -/
theorem input_minor_bounds_real {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (V : κ → EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) {D : ℕ} {H : ℝ}
    (hD : 0 < D) (hH : 1 ≤ H) (hp : LinearIndependent ℝ V)
    (hint : ∃ A : Matrix ι κ ℤ, ∃ t : ι → ℤ,
      (∀ i j, |(A i j : ℝ)| ≤ H ∧ (A i j : ℝ) = (D : ℝ) * V j i) ∧
      (∀ i, |(t i : ℝ)| ≤ H ∧ (t i : ℝ) = (D : ℝ) * b i))
    (S : Finset κ) (hS : S.Nonempty) (u : S → ℝ)
    (hmin : ∀ w : S → ℝ, ‖(∑ i, u i • V i.val) - b‖ ≤ ‖(∑ i, w i • V i.val) - b‖) :
    let B : ℝ := (Fintype.card κ).factorial * (Fintype.card ι * H ^ 2) ^ Fintype.card κ
    (∃ a : S → ℤ, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ B ∧
      ∀ i, |(a i : ℝ)| ≤ B ∧ u i = (a i : ℝ) / d) ∧
    (∀ i, |u i| ≤ B) ∧
    (∀ j, inner ℝ (V j) ((∑ i, u i • V i.val) - b) ≠ 0 →
      1 / ((D : ℝ) ^ 2 * B) ≤ |inner ℝ (V j) ((∑ i, u i • V i.val) - b)|) := by
  intro B
  have hint' : CommonIntegerInput V b D ⌊H⌋₊ := by
    obtain ⟨A, t, hA, ht⟩ := hint
    refine ⟨A, t, ?_, ?_⟩
    · intro i j
      refine ⟨Nat.le_floor ?_, (hA i j).2⟩
      simpa only [Nat.cast_natAbs, Int.cast_abs] using (hA i j).1
    · intro i
      refine ⟨Nat.le_floor ?_, (ht i).2⟩
      simpa only [Nat.cast_natAbs, Int.cast_abs] using (ht i).1
  obtain ⟨hcommon, hcoeff, hgrad⟩ := input_minor_bounds V b hD
    ((Nat.one_le_floor_iff H).mpr hH) hp hint' S hS u hmin
  have hB : (minorBound (Fintype.card ι) (Fintype.card κ) ⌊H⌋₊ : ℝ) ≤ B := by
    dsimp [B, minorBound]
    push_cast
    gcongr
    exact Nat.floor_le (by linarith)
  obtain ⟨a, d, hd, hdB, ha⟩ := hcommon
  have hdB' : (d : ℝ) ≤ (minorBound (Fintype.card ι) (Fintype.card κ) ⌊H⌋₊ : ℝ) := by
    exact_mod_cast hdB
  have hBpos : (0 : ℝ) < minorBound (Fintype.card ι) (Fintype.card κ) ⌊H⌋₊ :=
    lt_of_lt_of_le (by exact_mod_cast hd) hdB'
  refine ⟨⟨a, d, hd, hdB'.trans hB, ?_⟩, fun i => (hcoeff i).trans hB, ?_⟩
  · intro i
    refine ⟨le_trans ?_ hB, (ha i).2⟩
    have h : ((a i).natAbs : ℝ) ≤ (minorBound (Fintype.card ι) (Fintype.card κ) ⌊H⌋₊ : ℝ) := by
      exact_mod_cast (ha i).1
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  · intro j hj
    apply le_trans ?_ (hgrad j hj)
    apply one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos (by exact_mod_cast hD)) hBpos)
    exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)

end
end SPLP.Encoding
