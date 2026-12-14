/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ForestCoordinateRun

namespace SPLP.Forest
noncomputable section
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]

/-- The metric, polytope and oracle assertions of `lem:gencoord`. The actual
run correspondence, including internal correction data, is assembled below.
The widths may be any positive widths, including all printed edge powers. -/
theorem generator_coordinates (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (hAB : ∀ j, 0 < A j + B j) :
    Function.Injective (GramSpace.psi F hF) ∧
    (∀ a b : GramSpace F hF, inner ℝ (GramSpace.psi F hF a) (GramSpace.psi F hF b) =
      inner ℝ a b ∧ inner ℝ a b = ∑ i, ∑ j, gram F i j * (a : ι → ℝ) i * (b : ι → ℝ) j) ∧
    (∀ a : ι → ℝ, a ≠ 0 → 0 < ∑ i, ∑ j, gram F i j * a i * a j) ∧
    Set.BijOn (GramSpace.psi F hF) (GramSpace.box F hF A B) (basePolytope (setFunction F A B)) ∧
    (basePolytope (setFunction F A B)).extremePoints ℝ =
      GramSpace.psi F hF '' (GramSpace.box F hF A B).extremePoints ℝ ∧
    (∀ z : GramSpace F hF, ∀ j, inner ℝ (generator F j) (GramSpace.psi F hF z) =
      ∑ i, gram F j i * (z : ι → ℝ) i) ∧
    (∀ tie : α → ℕ, Function.Injective tie → ∀ z : GramSpace F hF,
      orderOracle F A B tie (GramSpace.psi F hF z) =
        GramSpace.psi F hF (GramSpace.oracle F hF A B tie z) ∧
      GramSpace.oracle F hF A B tie z ∈ GramSpace.box F hF A B ∧
      (∀ x ∈ GramSpace.box F hF A B,
        inner ℝ (GramSpace.oracle F hF A B tie z) z ≤ inner ℝ x z) ∧
      (∀ j, 0 < (∑ i, gram F j i * (z : ι → ℝ) i) →
        (GramSpace.oracle F hF A B tie z : ι → ℝ) j = -B j) ∧
      (∀ j, (∑ i, gram F j i * (z : ι → ℝ) i) < 0 →
        (GramSpace.oracle F hF A B tie z : ι → ℝ) j = A j) ∧
      (∀ j, (∑ i, gram F j i * (z : ι → ℝ) i) = 0 →
        ((GramSpace.oracle F hF A B tie z : ι → ℝ) j = -B j ↔
          tie (F.head j) < tie (F.tail j)))) := by
  refine ⟨GramSpace.psi_injective F hF, ?_, gram_positive_definite F hF,
    GramSpace.psi_bijOn F hF A B, GramSpace.extremePoints_image F hF A B (fun j => (hAB j).le),
    generator_price F, ?_⟩
  · exact fun a b => ⟨rfl, GramSpace.inner_gram F hF a b⟩
  · intro tie htie z
    obtain ⟨hmem, hmin⟩ := GramSpace.oracle_minimizes F hF A B (fun j => (hAB j).le) tie htie z
    exact ⟨GramSpace.orderOracle_eq F hF A B tie htie z, hmem, hmin,
      GramSpace.oracle_positive F hF A B tie z,
      GramSpace.oracle_negative F hF A B tie z,
      GramSpace.oracle_zero_lower_iff F hF A B hAB tie htie z⟩

/-- Both directions of the complete run assertion in `lem:gencoord`, for
arbitrary starting coefficients and duration. All internal correction data
are preserved by `GramSpace.projection_iff`, `correction_step_iff`, and
`correctionPath_iff`, for every finite maintained listing and support path. -/
theorem generator_runs (F : OrientedGraph α ι) (hF : F.graph.IsAcyclic)
    (A B : ι → ℝ) (tie : α → ℕ) (htie : Function.Injective tie)
    (start : GramSpace F hF) (N : ℕ) :
    (∀ run : WolfeRun (GramSpace.oracle F hF A B tie) start N,
      ∃ target : WolfeRun (orderOracle F A B tie) (GramSpace.psi F hF start) N,
        (∀ m ≤ N, target.point m = GramSpace.psi F hF (run.point m) ∧
          target.corral m = GramSpace.psi F hF '' run.corral m) ∧
        target.minorCount = run.minorCount ∧
        (∀ m ≤ N, orderOracle F A B tie (target.point m) =
          GramSpace.psi F hF (GramSpace.oracle F hF A B tie (run.point m)))) ∧
    (∀ target : WolfeRun (orderOracle F A B tie) (GramSpace.psi F hF start) N,
      ∃ run : WolfeRun (GramSpace.oracle F hF A B tie) start N,
        (∀ m ≤ N, GramSpace.psi F hF (run.point m) = target.point m ∧
          GramSpace.psi F hF '' run.corral m = target.corral m) ∧
        run.minorCount = target.minorCount ∧
        (∀ m ≤ N, GramSpace.psi F hF (GramSpace.oracle F hF A B tie (run.point m)) =
          orderOracle F A B tie (target.point m))) := by
  constructor
  · intro run
    obtain ⟨hstates, hminor, horacle⟩ := GramSpace.mapRun_correspondence F hF A B tie htie run
    exact ⟨GramSpace.mapRun F hF A B tie htie run, fun m _ => hstates m, hminor, fun m _ => horacle m⟩
  · intro target
    exact ⟨GramSpace.pullbackRun F hF A B tie htie target,
      GramSpace.pullbackRun_correspondence F hF A B tie htie target⟩

end
end SPLP.Forest
