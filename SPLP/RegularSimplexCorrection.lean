/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RegularSimplexGeometry
import SPLP.RatioDeletion
import SPLP.WolfeEncoding

/-! Threshold monotonicity for the actual ratio/deletion loop, including
zero-length steps caused by sequential deletion of tied zeros. -/
namespace SPLP.RegularSimplex
noncomputable section
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

theorem threshold_insert {a : EuclideanSpace ℝ α} {A : Finset α}
    (hA : A.Nonempty) {e : α} (he : e ∉ A) (ha : a e < threshold a A) :
    a e < threshold a (insert e A) ∧ threshold a (insert e A) < threshold a A := by
  have h1 := threshold_identity a hA
  have h2 := threshold_identity a (Finset.insert_nonempty e A)
  rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one,
    Finset.sum_insert he] at h2
  have hn : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  constructor <;> nlinarith

theorem threshold_delete {a : EuclideanSpace ℝ α} {A D : Finset α}
    (hD : D ⊆ A) (hB : (A \ D).Nonempty)
    (ha : ∀ i ∈ D, threshold a A ≤ a i) :
    threshold a (A \ D) ≤ threshold a A := by
  have hA : A.Nonempty := hB.mono Finset.sdiff_subset
  have h1 := threshold_identity a hA
  have h2 := threshold_identity a hB
  have hs := Finset.sum_sdiff (f := fun i => a i) hD
  have hn : ((A \ D).card : ℝ) + D.card = A.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hD
  have hl : (D.card : ℝ) * threshold a A ≤ ∑ i ∈ D, a i := by
    simpa using Finset.sum_le_sum (s := D) ha
  have hp : (0 : ℝ) < (A \ D).card := by exact_mod_cast Finset.card_pos.mpr hB
  rw [← hn, add_mul] at h1
  nlinarith

theorem zero_mix_height {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {A : Finset α} {v z : α → ℝ} {θ : ℝ}
    (hz : AffineProjectionOn (vertex a w) A z)
    (hv : ∀ i ∈ A, 0 ≤ v i) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hzero : θ = 0 → ∀ i ∈ A, v i = 0 → threshold a A ≤ a i)
    {i : α} (hi : i ∈ A) (hm : mixWeights v z θ i = 0) : threshold a A ≤ a i := by
  by_cases ht : θ = 0
  · exact hzero ht i hi (by simpa [mixWeights, ht] using hm)
  · have htpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm ht)
    have hn := mul_nonneg (sub_nonneg.mpr hθ1) (hv i hi)
    have hc := projection_coefficients hw hz i hi
    unfold mixWeights at hm
    by_contra h
    have hp := mul_pos htpos (show 0 < z i by linarith)
    linarith

/-- Warm zero coefficients already above the current threshold cannot
become eligible for reinsertion after further corrections. -/
theorem correction_monotone {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {A B : Finset α} {v u : α → ℝ} {n : ℕ}
    (run : MinorCorrection (vertex a w) A v B u n)
    (hv : ∀ i ∈ A, 0 ≤ v i)
    (hzero : ∀ i ∈ A, v i = 0 → threshold a A ≤ a i) :
    threshold a B ≤ threshold a A ∧ ∀ i ∈ A, i ∉ B → threshold a B ≤ a i := by
  revert hv hzero
  induction run with
  | accept hz hp =>
    intro _ _
    exact ⟨le_rfl, fun _ hi hn => (hn hi).elim⟩
  | @delete A v z θ D B u n hz hbad hstep hD hnext ih =>
    intro hv hzero
    have hbound (i : α) (hi : i ∈ A) (hmi : mixWeights v z θ i = 0) :
        threshold a A ≤ a i := zero_mix_height hw hz hv hstep.1 hstep.2.1
          (fun _ => hzero) hi hmi
    have hsub : D ⊆ A := hD.2.1.trans (Finset.filter_subset _ _)
    have hne : (A \ D).Nonempty := by
      have hn := hnext.projection_count
      exact Finset.card_pos.mp (by omega)
    have hd := threshold_delete hsub hne
      (fun i hi => hbound i (hsub hi) (Finset.mem_filter.mp (hD.2.1 hi)).2)
    obtain ⟨hm, hr⟩ := ih
      (fun i hi => hstep.2.2.1 i (Finset.sdiff_subset hi))
      (fun i hi hzi => hd.trans (hbound i (Finset.sdiff_subset hi) hzi))
    refine ⟨hm.trans hd, ?_⟩
    intro i hi hn
    by_cases hiD : i ∈ D
    · exact (hm.trans hd).trans (hbound i hi (Finset.mem_filter.mp (hD.2.1 hiD)).2)
    · exact hr i (Finset.mem_sdiff.mpr ⟨hi, hiD⟩) hn

/-- At the first correction, every warm zero has positive projected weight,
so the ratio scan cannot return a zero step. -/
theorem first_step_pos {A : Finset α} {v z : α → ℝ} {θ : ℝ}
    (hv : ∀ i ∈ A, 0 ≤ v i)
    (hzero : ∀ i ∈ A, v i = 0 → 0 < z i)
    (hstep : MaximalFeasibleStep A v z θ) : 0 < θ := by
  have he := RatioScan.step_eq A v z hv hstep
  rcases RatioScan.step_cases A v z with h | ⟨i, hi, hzi, h⟩
  · rw [← he, h]; norm_num
  · have hp : 0 < v i := by
      by_contra hn
      have hz : v i = 0 := le_antisymm (le_of_not_gt hn) (hv i hi)
      have hh := hzero i hi hz
      linarith
    rw [← he, h]
    exact div_pos hp (sub_pos.mpr hzi)

/-- A major cycle starts with positive old weights and one new zero weight.
This handles the first step separately and every later deletion uniformly. -/
theorem correction_from_entry {a : EuclideanSpace ℝ α} {w : ℝ} (hw : w ≠ 0)
    {A B : Finset α} {v u : α → ℝ} {n : ℕ}
    (run : MinorCorrection (vertex a w) A v B u n)
    (hv : ∀ i ∈ A, 0 ≤ v i)
    (hzero : ∀ i ∈ A, v i = 0 → a i < threshold a A) :
    threshold a B ≤ threshold a A ∧ ∀ i ∈ A, i ∉ B → threshold a B ≤ a i := by
  cases run with
  | accept hz hp => exact ⟨le_rfl, fun _ hi hn => (hn hi).elim⟩
  | @delete A v z θ D B u n hz hbad hstep hD hnext =>
    have ht := first_step_pos hv (fun i hi hvi => by
      rw [projection_coefficients hw hz i hi]
      exact sub_pos.mpr (hzero i hi hvi)) hstep
    have hbound (i : α) (hi : i ∈ A) (hmi : mixWeights v z θ i = 0) :
        threshold a A ≤ a i := zero_mix_height hw hz hv hstep.1 hstep.2.1
          (fun h => (ht.ne' h).elim) hi hmi
    have hsub : D ⊆ A := hD.2.1.trans (Finset.filter_subset _ _)
    have hne : (A \ D).Nonempty := by
      have hn := hnext.projection_count
      exact Finset.card_pos.mp (by omega)
    have hd := threshold_delete hsub hne
      (fun i hi => hbound i (hsub hi) (Finset.mem_filter.mp (hD.2.1 hi)).2)
    obtain ⟨hm, hr⟩ := correction_monotone hw hnext
      (fun i hi => hstep.2.2.1 i (Finset.sdiff_subset hi))
      (fun i hi hzi => hd.trans (hbound i (Finset.sdiff_subset hi) hzi))
    refine ⟨hm.trans hd, ?_⟩
    intro i hi hn
    by_cases hiD : i ∈ D
    · exact (hm.trans hd).trans (hbound i hi (Finset.mem_filter.mp (hD.2.1 hiD)).2)
    · exact hr i (Finset.mem_sdiff.mpr ⟨hi, hiD⟩) hn

end
end SPLP.RegularSimplex
