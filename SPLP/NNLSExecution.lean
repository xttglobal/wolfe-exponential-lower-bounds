/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.CorrectionPathCongruence

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- The literal gradient product used by the NNLS entering rule. -/
def nnlsGradient (p : κ → E) (b : E) (A : Finset κ) (w : κ → ℝ) (i : κ) : ℝ :=
  inner ℝ (p i) (weightedPoint p A w-b)

/-- One actual NNLS major update: select a negative minimum gradient,
insert its column with coefficient zero, and perform the complete legal
least-squares correction. The list records every minor projection. -/
def NNLSMajorStep (p : κ → E) (b : E) (A : Finset κ) (w : κ → ℝ)
    (B : Finset κ) (u : κ → ℝ) (path : List (Finset κ)) : Prop :=
  ∃ i : κ,i∉A ∧ nnlsGradient p b A w i<0 ∧
    (∀ j : κ,nnlsGradient p b A w i≤nnlsGradient p b A w j) ∧
    CorrectionPath (LeastSquaresProjectionOn p b) (insert i A) (Function.update w i 0) B u path

/-- A complete NNLS execution from zero, with its actual termination test.
No trajectory, number of updates, uniqueness, or recursive schedule is
assumed by this definition. -/
structure NNLSRun (p : κ → E) (b : E) (N : ℕ) where
  support : ℕ → Finset κ
  weights : ℕ → κ → ℝ
  minorPath : ℕ → List (Finset κ)
  initial_support : support 0=∅
  initial_weights : weights 0=0
  step : ∀ m<N,NNLSMajorStep p b (support m) (weights m)
    (support (m+1)) (weights (m+1)) (minorPath m)
  terminal : ∀ i : κ,0≤nnlsGradient p b (support N) (weights N) i

theorem CorrectionPath.output_positive {P : Finset κ → (κ → ℝ) → Prop}
    {A B : Finset κ} {w u : κ → ℝ} {path : List (Finset κ)}
    (run : CorrectionPath P A w B u path) : ∀ i∈B,0<u i := by
  induction run with
  | accept _ hp => exact hp
  | delete _ _ _ _ _ ih => exact ih

theorem NNLSMajorStep.output_projection {p : κ → E} {b : E} {A B : Finset κ}
    {w u : κ → ℝ} {path : List (Finset κ)} (h : NNLSMajorStep p b A w B u path) :
    LeastSquaresProjectionOn p b B u ∧ ∀ i∈B,0<u i := by
  obtain ⟨i,_,_,_,run⟩ := h
  exact ⟨run.output_projection,run.output_positive⟩

theorem NNLSRun.completed_projection {p : κ → E} {b : E} {N m : ℕ}
    (run : NNLSRun p b N) (hm : 0<m) (hN : m≤N) :
    LeastSquaresProjectionOn p b (run.support m) (run.weights m) ∧
      ∀ i∈run.support m,0<run.weights m i := by
  have ht : m-1<N := by omega
  have he : m-1+1=m := by omega
  have h := (run.step (m-1) ht).output_projection
  rwa [he] at h

/-- An entering update uses the same physical warm point as the preceding
completed support; only the new coefficient is reset to zero. -/
theorem nnls_insert_warm_point (p : κ → E) (A : Finset κ) (w : κ → ℝ) (i : κ) (hi : i∉A) :
    weightedPoint p (insert i A) (Function.update w i 0)=weightedPoint p A w := by
  rw [weightedPoint,Finset.sum_insert hi]
  simp only [Function.update_self,zero_smul,zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j≠i := by intro he;exact hi (he ▸ hj)
  rw [Function.update_of_ne hji]

end
end SPLP
