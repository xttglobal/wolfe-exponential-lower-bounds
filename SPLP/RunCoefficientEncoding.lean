/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.InputEncoding

namespace SPLP
open Encoding
noncomputable section

/-- The original exact-run scalars together with every completed corral's
barycentric coefficients. Includes initialization and termination; the labels
need not be those chosen by a particular execution witness. -/
inductive RunScalarWithCoefficients {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {start : EuclideanSpace ℝ ι} {N : ℕ} (run : WolfeRun oracle start N) : ℝ → Prop
  | scalar {x : ℝ} (h : RunScalar run x) : RunScalarWithCoefficients run x
  | coefficient {κ : Type} (m : ℕ) (hm : m ≤ N)
      (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (w : κ → ℝ)
      (hp : AffineIndependent ℝ p) (hr : maintainedSet p A = run.corral m)
      (hs : ∑ i ∈ A, w i = 1) (hy : weightedPoint p A w = run.point m)
      (i : κ) (hi : i ∈ A) : RunScalarWithCoefficients run (w i)

/-- A fresh projection bound, independent of both elapsed cycles and the
minor-loop length, covers arbitrary labels of any completed corral. -/
theorem WolfeRun.completed_coefficient_encoding {ι κ : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {start : EuclideanSpace ℝ ι} {N H : ℕ} (run : WolfeRun oracle start N)
    (hH : 1 ≤ H) (hstart : IntegerVectorBound start H)
    (horacle : ∀ y, IntegerVectorBound (oracle y) H) {m : ℕ} (hm : m ≤ N)
    (p : κ → EuclideanSpace ℝ ι) (A : Finset κ) (w : κ → ℝ)
    (hp : AffineIndependent ℝ p) (hr : maintainedSet p A = run.corral m)
    (hs : ∑ i ∈ A, w i = 1) (hy : weightedPoint p A w = run.point m)
    (i : κ) (hi : i ∈ A) : FractionBound (w i) (projectionBound (Fintype.card ι) H) := by
  classical
  have hz : AffineProjectionOn p A w := by
    refine ⟨hs, ?_⟩
    rw [hr, hy]
    exact run.affine_minimum hm
  have hint : ∀ j ∈ A, IntegerVectorBound (p j) H := by
    intro j hj
    exact run.integer_vertices hstart horacle hm (p j) (hr ▸ ⟨j, hj, rfl⟩)
  exact (projection_on_encoding hH hint (hp.subtype (↑A : Set κ)) hz).1.coordinate hi

theorem WolfeRun.scalar_with_coefficients_encoding {ι : Type} [Fintype ι]
    {oracle : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {start : EuclideanSpace ℝ ι} {N H c : ℕ} (run : WolfeRun oracle start N)
    (hc : 2 ≤ c) (hd : 1 ≤ Fintype.card ι) (hH : 1 ≤ H) (hHc : H ≤ c^Fintype.card ι)
    (hstart : IntegerVectorBound start H) (horacle : ∀ y, IntegerVectorBound (oracle y) H)
    (hshort : ∀ m < N, run.minorCount m ≤ 2) {x : ℝ}
    (hx : RunScalarWithCoefficients run x) :
    ∃ q : ℚ, (q : ℝ) = x ∧ rationalBits q ≤ 1600 * (c.log2 + 1) * Fintype.card ι^2 + 3 := by
  have hb : FractionBound x (scalarHeight c (Fintype.card ι)) := by
    cases hx with
    | scalar h => exact run.scalar_encoding hc hd hH hHc hstart horacle hshort h
    | coefficient m hm p A w hp hr hs hy i hi =>
      have hnum := short_stage_heights hc hd hHc
      exact (run.completed_coefficient_encoding hH hstart horacle hm p A w hp hr hs hy i hi).mono
        ((hnum.1.trans hnum.2.1).trans (scalar_heights hc hd).1)
  have he : 2 * (c.log2 + 1) * (800 * Fintype.card ι^2) + 3 =
      1600 * (c.log2 + 1) * Fintype.card ι^2 + 3 := by ring
  simpa only [he] using hb.binary_encoding (le_refl (c^(800 * Fintype.card ι^2)))

end
end SPLP
