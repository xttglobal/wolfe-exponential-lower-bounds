/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeCorrection

namespace SPLP
noncomputable section
variable {κ : Type} [DecidableEq κ]

/-- The affine/least-squares correction convention with its complete list
of maintained supports exposed. Each entry corresponds to one projection. -/
inductive CorrectionPath (projection : Finset κ → (κ → ℝ) → Prop) :
    Finset κ → (κ → ℝ) → Finset κ → (κ → ℝ) → List (Finset κ) → Prop
  | accept {A w z} (projected : projection A z) (positive : ∀ i ∈ A, 0 < z i) :
      CorrectionPath projection A w A z [A]
  | delete {A w z θ D B u path} (projected : projection A z)
      (nonpositive : ∃ i ∈ A, z i ≤ 0) (step : MaximalFeasibleStep A w z θ)
      (deletion : AllowedDeletion A (mixWeights w z θ) D)
      (next : CorrectionPath projection (A \ D) (mixWeights w z θ) B u path) :
      CorrectionPath projection A w B u (A :: path)

theorem CorrectionPath.length_pos {P : Finset κ → (κ → ℝ) → Prop}
    {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (h : CorrectionPath P A w B u path) : 0 < path.length := by cases h <;> simp

theorem CorrectionPath.to_minor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : κ → E} {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (h : CorrectionPath (AffineProjectionOn p) A w B u path) :
    MinorCorrection p A w B u path.length := by
  induction h with
  | accept hz hp => exact .accept hz hp
  | delete hz hbad hθ hD _ ih => exact .delete hz hbad hθ hD ih

theorem MinorCorrection.exists_path {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : κ → E} {A B : Finset κ} {w u : κ → ℝ} {n : ℕ}
    (h : MinorCorrection p A w B u n) :
    ∃ path, path.length = n ∧ CorrectionPath (AffineProjectionOn p) A w B u path := by
  induction h with
  | @accept A w z hz hp => exact ⟨[A], rfl, .accept hz hp⟩
  | @delete A w z θ D B u n hz hbad hθ hD _ ih =>
    obtain ⟨path, hn, hpath⟩ := ih
    exact ⟨A :: path, by simp [hn], .delete hz hbad hθ hD hpath⟩

omit [DecidableEq κ] in
theorem mixWeights_sum (A : Finset κ) (w z : κ → ℝ) (θ : ℝ) :
    (∑ i ∈ A, mixWeights w z θ i) = (1 - θ) * (∑ i ∈ A, w i) + θ * (∑ i ∈ A, z i) := by
  simp [mixWeights, Finset.sum_add_distrib, Finset.mul_sum]

theorem AllowedDeletion.sum_sdiff {A D : Finset κ} {w : κ → ℝ}
    (hD : AllowedDeletion A w D) : (∑ i ∈ A \ D, w i) = ∑ i ∈ A, w i := by
  apply Finset.sum_subset Finset.sdiff_subset
  intro i hi hin
  have hiD : i ∈ D := by simpa only [Finset.mem_sdiff, hi, true_and, not_not] using hin
  exact (Finset.mem_filter.mp (hD.2.1 hiD)).2

theorem CorrectionPath.output_sum_one {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : κ → E} {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (h : CorrectionPath (AffineProjectionOn p) A w B u path) : ∑ i ∈ B, u i = 1 := by
  induction h with
  | accept hz _ => exact hz.1
  | delete _ _ _ _ _ ih => exact ih

end
end SPLP
