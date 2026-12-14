/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestCoordinateOracle
import SPLP.WolfePullback

namespace SPLP.Forest.GramSpace
noncomputable section
open scoped Classical
variable {α ι κ : Type} [Fintype α] [Fintype ι] [DecidableEq α]
variable (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)

def coefficients : EuclideanSpace ℝ α → GramSpace F hF := coefficientMap F

theorem coefficients_leftInverse : Function.LeftInverse (coefficients F hF) (psi F hF) :=
  coefficientMap_embed F hF

theorem improving_iff (v y : GramSpace F hF) :
    inner ℝ (psi F hF v) (psi F hF y) < ‖psi F hF y‖ ^ 2 ↔
      inner ℝ v y < ‖y‖ ^ 2 := (transfer F hF).improving_iff v y

theorem projection_iff (p : κ → GramSpace F hF) (A : Finset κ) (z : κ → ℝ) :
    AffineProjectionOn (psi F hF ∘ p) A z ↔ AffineProjectionOn p A z :=
  (transfer F hF).projection_iff p A z

theorem correctionPath_iff [DecidableEq κ] (p : κ → GramSpace F hF)
    (A B : Finset κ) (w u : κ → ℝ) (path : List (Finset κ)) :
    CorrectionPath (AffineProjectionOn (psi F hF ∘ p)) A w B u path ↔
      CorrectionPath (AffineProjectionOn p) A w B u path :=
  (transfer F hF).correctionPath_iff p A B w u path

/-- Every single correction step has exactly the same projection, warm
weights, numerical step, and permitted deletion set in the two spaces. -/
theorem correction_step_iff [DecidableEq κ] (p : κ → GramSpace F hF)
    (A D : Finset κ) (w z : κ → ℝ) (θ : ℝ) :
    (AffineProjectionOn (psi F hF ∘ p) A z ∧ (∃ i ∈ A, z i ≤ 0) ∧
      MaximalFeasibleStep A w z θ ∧ AllowedDeletion A (mixWeights w z θ) D) ↔
    (AffineProjectionOn p A z ∧ (∃ i ∈ A, z i ≤ 0) ∧
      MaximalFeasibleStep A w z θ ∧ AllowedDeletion A (mixWeights w z θ) D) := by
  rw [projection_iff]

def mapRun (A B : ι → ℝ) (tie : α → ℕ) (htie : Function.Injective tie)
    {start : GramSpace F hF} {N : ℕ} (run : WolfeRun (oracle F hF A B tie) start N) :
    WolfeRun (orderOracle F A B tie) (psi F hF start) N :=
  (transfer F hF).mapRun (orderOracle_eq F hF A B tie htie) run

def pullbackRun (A B : ι → ℝ) (tie : α → ℕ) (htie : Function.Injective tie)
    {start : GramSpace F hF} {N : ℕ}
    (run : WolfeRun (orderOracle F A B tie) (psi F hF start) N) :
    WolfeRun (oracle F hF A B tie) start N :=
  (transfer F hF).pullbackRun (coefficients F hF) (coefficients_leftInverse F hF)
    (orderOracle_eq F hF A B tie htie) run

theorem pullbackRun_correspondence (A B : ι → ℝ) (tie : α → ℕ)
    (htie : Function.Injective tie) {start : GramSpace F hF} {N : ℕ}
    (run : WolfeRun (orderOracle F A B tie) (psi F hF start) N) :
    let source := pullbackRun F hF A B tie htie run
    (∀ m ≤ N, psi F hF (source.point m) = run.point m ∧
      psi F hF '' source.corral m = run.corral m) ∧
    source.minorCount = run.minorCount ∧
    (∀ m ≤ N, psi F hF (oracle F hF A B tie (source.point m)) =
      orderOracle F A B tie (run.point m)) := by
  intro source
  have hinv := (transfer F hF).run_in_image (coefficients F hF)
    (coefficients_leftInverse F hF) (orderOracle_eq F hF A B tie htie) run
  refine ⟨fun m hm => ⟨(hinv m hm).2, (hinv m hm).1⟩, rfl, ?_⟩
  intro m hm
  rw [← orderOracle_eq F hF A B tie htie]
  exact congrArg (orderOracle F A B tie) (hinv m hm).2

theorem mapRun_correspondence (A B : ι → ℝ) (tie : α → ℕ)
    (htie : Function.Injective tie) {start : GramSpace F hF} {N : ℕ}
    (run : WolfeRun (oracle F hF A B tie) start N) :
    let target := mapRun F hF A B tie htie run
    (∀ m, target.point m = psi F hF (run.point m) ∧
      target.corral m = psi F hF '' run.corral m) ∧
    target.minorCount = run.minorCount ∧
    (∀ m, orderOracle F A B tie (target.point m) =
      psi F hF (oracle F hF A B tie (run.point m))) := by
  exact ⟨fun _ => ⟨rfl, rfl⟩, rfl, fun _ => orderOracle_eq F hF A B tie htie _⟩

end
end SPLP.Forest.GramSpace
