/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.RatioStepScan

namespace SPLP.RatioScan
noncomputable section
variable {κ : Type} [DecidableEq κ]

def zeroSet (A : Finset κ) (w z : κ → ℝ) : Finset κ :=
  A.filter (fun i => mixWeights w z (step A w z) i=0)

/-- `none` requests simultaneous deletion. A supplied boundary coordinate
requests its singleton; invalid requests fall back to simultaneous deletion. -/
def deletion (A : Finset κ) (w z : κ → ℝ) : Option κ → Finset κ
  | none => zeroSet A w z
  | some i => if i ∈ zeroSet A w z then {i} else zeroSet A w z

omit [DecidableEq κ] in
theorem zeroSet_nonempty (A : Finset κ) (w z : κ → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hz : ∃ i ∈ A, z i ≤ 0) : (zeroSet A w z).Nonempty := by
  obtain ⟨i,hi,he⟩ := step_zero_coefficient A w z hw hz
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩

theorem deletion_spec (A : Finset κ) (w z : κ → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hz : ∃ i ∈ A, z i ≤ 0) (pick : Option κ) :
    AllowedDeletion A (mixWeights w z (step A w z)) (deletion A w z pick) := by
  have hzero := zeroSet_nonempty A w z hw hz
  have hall : AllowedDeletion A (mixWeights w z (step A w z)) (zeroSet A w z) :=
    ⟨hzero,Finset.Subset.refl _,Or.inr rfl⟩
  cases pick with
  | none => exact hall
  | some i =>
    by_cases hi : i ∈ zeroSet A w z
    · rw [deletion,if_pos hi]
      exact ⟨Finset.singleton_nonempty i,Finset.singleton_subset_iff.mpr hi,Or.inl (by simp)⟩
    · simpa only [deletion,if_neg hi] using hall

/-- Every legal tied-deletion choice is implemented, not only the default
simultaneous convention. This permits arbitrary single-coordinate orders. -/
theorem deletion_complete (A : Finset κ) (w z : κ → ℝ) (D : Finset κ)
    (hD : AllowedDeletion A (mixWeights w z (step A w z)) D) :
    ∃ pick, deletion A w z pick=D := by
  rcases hD.2.2 with hsingle | hall
  · obtain ⟨i,he⟩ := Finset.card_eq_one.mp hsingle
    have hi : i ∈ zeroSet A w z := hD.2.1 (by rw [he];simp)
    exact ⟨some i,by rw [deletion,if_pos hi,he]⟩
  · exact ⟨none,hall.symm⟩

omit [DecidableEq κ] in
theorem step_eq (A : Finset κ) (w z : κ → ℝ) (hw : ∀ i ∈ A, 0 ≤ w i)
    {θ : ℝ} (hθ : MaximalFeasibleStep A w z θ) : step A w z=θ :=
  (step_spec A w z hw).unique hθ (fun _ _ => rfl)

/-- A semantic correction step is reproduced with the identical segment
parameter and exactly its requested zero-coordinate deletion. -/
theorem step_deletion_complete (A : Finset κ) (w z : κ → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) {θ : ℝ} (hθ : MaximalFeasibleStep A w z θ)
    (D : Finset κ) (hD : AllowedDeletion A (mixWeights w z θ) D) :
    step A w z=θ ∧ ∃ pick, deletion A w z pick=D := by
  have he := step_eq A w z hw hθ
  refine ⟨he,deletion_complete A w z D ?_⟩
  rwa [he]

end
end SPLP.RatioScan
