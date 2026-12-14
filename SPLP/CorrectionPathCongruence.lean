/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WeightedLiftUniqueness

namespace SPLP
noncomputable section
variable {κ : Type} [DecidableEq κ]

omit [DecidableEq κ] in
theorem MaximalFeasibleStep.congr {A : Finset κ} {w z w' z' : κ → ℝ} {θ : ℝ}
    (h : MaximalFeasibleStep A w z θ) (hw : ∀ i∈A,w' i=w i) (hz : ∀ i∈A,z' i=z i) :
    MaximalFeasibleStep A w' z' θ := by
  have hm (t : ℝ) (i : κ) (hi : i∈A) : mixWeights w' z' t i=mixWeights w z t i := by
    simp only [mixWeights,hw i hi,hz i hi]
  refine ⟨h.1,h.2.1,fun i hi => ?_,?_⟩
  · rw [hm θ i hi]
    exact h.2.2.1 i hi
  · intro t ht0 ht1 hf
    apply h.2.2.2 t ht0 ht1
    intro i hi
    rw [← hm t i hi]
    exact hf i hi

omit [DecidableEq κ] in
theorem AllowedDeletion.congr {A D : Finset κ} {w w' : κ → ℝ}
    (h : AllowedDeletion A w D) (hw : ∀ i∈A,w' i=w i) : AllowedDeletion A w' D := by
  have he : A.filter (fun i => w' i=0)=A.filter (fun i => w i=0) := by
    apply Finset.filter_congr
    intro i hi
    rw [hw i hi]
  simpa only [AllowedDeletion,he] using h

/-- Inactive coefficients have no effect on a correction execution. This
allows the actual zero-insertion warm vector to be compared with a
canonical expression without imposing conditions outside its support. -/
theorem CorrectionPath.warm_congr {P : Finset κ → (κ → ℝ) → Prop}
    {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (run : CorrectionPath P A w B u path) (w' : κ → ℝ) (hw : ∀ i∈A,w' i=w i) :
    CorrectionPath P A w' B u path := by
  induction run generalizing w' with
  | accept hz hp => exact .accept hz hp
  | @delete A w z θ D B u path hz hbad hθ hD hnext ih =>
    have hm : ∀ i∈A,mixWeights w' z θ i=mixWeights w z θ i := by
      intro i hi
      simp only [mixWeights,hw i hi]
    exact .delete hz hbad (hθ.congr hw (fun _ _ => rfl)) (hD.congr hm)
      (ih (mixWeights w' z θ) (fun i hi => hm i (Finset.sdiff_subset hi)))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq κ] in
theorem AffineProjectionOn.congr_weights {p : κ → E} {A : Finset κ} {w z : κ → ℝ}
    (hw : AffineProjectionOn p A w) (he : ∀ i∈A,z i=w i) : AffineProjectionOn p A z := by
  have hs : ∑ i∈A,z i=∑ i∈A,w i := Finset.sum_congr rfl he
  have hp : weightedPoint p A z=weightedPoint p A w :=
    Finset.sum_congr rfl (fun i hi => by rw [he i hi])
  exact ⟨hs.trans hw.1,fun v hv => hp.symm ▸ hw.2 v hv⟩

omit [DecidableEq κ] in
theorem LeastSquaresProjectionOn.congr_weights {p : κ → E} {b : E} {A : Finset κ} {w z : κ → ℝ}
    (hw : LeastSquaresProjectionOn p b A w) (he : ∀ i∈A,z i=w i) : LeastSquaresProjectionOn p b A z := by
  have hp : weightedPoint p A z=weightedPoint p A w :=
    Finset.sum_congr rfl (fun i hi => by rw [he i hi])
  intro v
  rw [hp]
  exact hw v

end
end SPLP
