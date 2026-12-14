/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.LeastSquaresProjection
import SPLP.CorrectionPath

namespace SPLP.Diagonal
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

def columns (ω : κ → ℝ) (p : κ → E) : κ → E := fun i => ω i • p i
def weights (ω w : κ → ℝ) : κ → ℝ := fun i => w i / ω i

omit [DecidableEq κ] in
theorem weightedPoint_eq (ω : κ → ℝ) (hω : ∀ i, 0 < ω i) (p : κ → E) (A : Finset κ) (w : κ → ℝ) :
    weightedPoint (columns ω p) A (weights ω w) = weightedPoint p A w := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [columns, weights, smul_smul, div_mul_cancel₀ _ (hω i).ne']

omit [DecidableEq κ] in
theorem weights_inverse (ω : κ → ℝ) (hω : ∀ i, 0 < ω i) (w : κ → ℝ) :
    weights (fun i => (ω i)⁻¹) (weights ω w) = w := by
  funext i
  simp [weights, (hω i).ne']

omit [DecidableEq κ] in
theorem columns_inverse (ω : κ → ℝ) (hω : ∀ i, 0 < ω i) (p : κ → E) :
    columns (fun i => (ω i)⁻¹) (columns ω p) = p := by
  funext i
  simp [columns, smul_smul, (hω i).ne']

omit [DecidableEq κ] in
theorem projection_scaled {ω : κ → ℝ} (hω : ∀ i, 0 < ω i) {p : κ → E} {b : E}
    {A : Finset κ} {u : κ → ℝ} (h : LeastSquaresProjectionOn p b A u) :
    LeastSquaresProjectionOn (columns ω p) b A (weights ω u) := by
  intro w
  rw [weightedPoint_eq ω hω p A u]
  have he : weightedPoint (columns ω p) A w = weightedPoint p A (fun i => ω i * w i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [columns, smul_smul, mul_comm]
  rw [he]
  exact h _

omit [DecidableEq κ] in
theorem projection_iff {ω : κ → ℝ} (hω : ∀ i, 0 < ω i) {p : κ → E} {b : E}
    {A : Finset κ} {u : κ → ℝ} :
    LeastSquaresProjectionOn (columns ω p) b A (weights ω u) ↔ LeastSquaresProjectionOn p b A u := by
  refine ⟨fun h => ?_, projection_scaled hω⟩
  simpa only [columns_inverse ω hω p, weights_inverse ω hω u] using
    projection_scaled (fun i => inv_pos.mpr (hω i)) h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ] in
theorem mix_identity (ω w z : κ → ℝ) (θ : ℝ) :
    mixWeights (weights ω w) (weights ω z) θ = weights ω (mixWeights w z θ) := by
  funext i
  unfold mixWeights weights
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ] in
theorem maximal_step_iff {ω : κ → ℝ} (hω : ∀ i, 0 < ω i)
    {A : Finset κ} {w z : κ → ℝ} {θ : ℝ} :
    MaximalFeasibleStep A (weights ω w) (weights ω z) θ ↔ MaximalFeasibleStep A w z θ := by
  have he (t : ℝ) : (∀ i ∈ A, 0 ≤ mixWeights (weights ω w) (weights ω z) t i) ↔
      ∀ i ∈ A, 0 ≤ mixWeights w z t i := by
    rw [mix_identity]
    simp only [weights, le_div_iff₀ (hω _), zero_mul]
  simp only [MaximalFeasibleStep, he]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ] in
theorem allowedDeletion_iff {ω : κ → ℝ} (hω : ∀ i, 0 < ω i)
    {A D : Finset κ} {w : κ → ℝ} : AllowedDeletion A (weights ω w) D ↔ AllowedDeletion A w D := by
  simp only [AllowedDeletion, weights, div_eq_zero_iff, (hω _).ne', or_false]

theorem correction_path_scaled {ω : κ → ℝ} (hω : ∀ i, 0 < ω i) {p : κ → E} {b : E}
    {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (h : CorrectionPath (LeastSquaresProjectionOn p b) A w B u path) :
    CorrectionPath (LeastSquaresProjectionOn (columns ω p) b) A (weights ω w) B (weights ω u) path := by
  induction h with
  | accept hz hp =>
    exact .accept (projection_scaled hω hz) (fun i hi => div_pos (hp i hi) (hω i))
  | @delete A w z θ D B u path hz hbad hθ hD _ ih =>
    refine .delete (D := D) (projection_scaled hω hz) ?_ ((maximal_step_iff hω).mpr hθ) ?_ ?_
    · obtain ⟨i, hi, hzi⟩ := hbad
      exact ⟨i, hi, div_nonpos_of_nonpos_of_nonneg hzi (hω i).le⟩
    · rw [mix_identity]
      exact (allowedDeletion_iff hω).mpr hD
    · simpa only [mix_identity] using ih

/-- Positive diagonal rescaling preserves the full support path and every
segment parameter, including ties. The correspondence is bidirectional. -/
theorem correction_path_iff {ω : κ → ℝ} (hω : ∀ i, 0 < ω i) {p : κ → E} {b : E}
    {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)} :
    CorrectionPath (LeastSquaresProjectionOn (columns ω p) b) A (weights ω w) B (weights ω u) path ↔
      CorrectionPath (LeastSquaresProjectionOn p b) A w B u path := by
  refine ⟨fun h => ?_, correction_path_scaled hω⟩
  simpa only [columns_inverse ω hω p, weights_inverse ω hω w, weights_inverse ω hω u] using
    correction_path_scaled (fun i => inv_pos.mpr (hω i)) h

end
end SPLP.Diagonal
