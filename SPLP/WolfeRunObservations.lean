/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ObservationReindex

namespace SPLP
noncomputable section

/-- A major-cycle observation carries the same listing, warm-start and
output premises as WolfeMajorCycle, together with its observed minor scalar. -/
def MajorObservation {d : ℕ} (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d))
    (C' : Set (EuclideanSpace ℝ (Fin d))) (y' : EuclideanSpace ℝ (Fin d)) (n : ℕ) (x : ℝ) : Prop :=
  inner ℝ (oracle y) y < ‖y‖^2 ∧
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p : ι → EuclideanSpace ℝ (Fin d))
      (w : ι → ℝ) (A : Finset ι) (u : ι → ℝ),
    Set.range p = insert (oracle y) C ∧ AffineIndependent ℝ p ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ weightedPoint p Finset.univ w = y ∧
    (∀ i, p i = oracle y → w i = 0) ∧ (∀ i, p i ≠ oracle y → 0 < w i) ∧
    MinorObservation p Finset.univ w A u n x ∧ maintainedSet p A = C' ∧ weightedPoint p A u = y'

theorem MajorObservation.run {d : ℕ} {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C C' : Set (EuclideanSpace ℝ (Fin d))} {y y' : EuclideanSpace ℝ (Fin d)} {n : ℕ} {x : ℝ}
    (h : MajorObservation oracle C y C' y' n x) : WolfeMajorCycle oracle C y C' y' n := by
  obtain ⟨hi,ι,hι,hd,p,w,A,u,hr,hp,hw,hs,hy,hzero,hpos,hobs,hC,hy'⟩ := h
  exact ⟨hi,ι,hι,hd,p,w,A,u,hr,hp,hw,hs,hy,hzero,hpos,hobs.run,hC,hy'⟩

inductive CompletedObservation {d : ℕ}
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (start : EuclideanSpace ℝ (Fin d)) (C : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ → Prop
  | coordinate (r : Fin d) : CompletedObservation oracle start C y (y r)
  | norm : CompletedObservation oracle start C y (‖y‖^2)
  | corralInner (v) (hv : v ∈ C) : CompletedObservation oracle start C y (inner ℝ v y)
  | oracleInner : CompletedObservation oracle start C y (inner ℝ (oracle y) y)
  | columnInner : CompletedObservation oracle start C y (inner ℝ (start-oracle y) y)
  | gap : CompletedObservation oracle start C y (‖y‖^2-inner ℝ (oracle y) y)
  | coefficient {ι : Type} (p : ι → EuclideanSpace ℝ (Fin d)) (A : Finset ι) (w : ι → ℝ)
      (independent : AffineIndependent ℝ p) (range : maintainedSet p A = C)
      (sum : ∑ i ∈ A, w i = 1) (point : weightedPoint p A w = y)
      (i : ι) (member : i ∈ A) : CompletedObservation oracle start C y (w i)

/-- All named scalar measurements of a completed legal run, with the
actual stopping index and minor counts. Vertex labels are unrestricted. -/
def RunObservation {d N : ℕ} {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {start : EuclideanSpace ℝ (Fin d)} (run : WolfeRun oracle start N) (x : ℝ) : Prop :=
  (∃ m, m ≤ N ∧ CompletedObservation oracle start (run.corral m) (run.point m) x) ∨
  ∃ m, m < N ∧ MajorObservation oracle (run.corral m) (run.point m)
    (run.corral (m+1)) (run.point (m+1)) (run.minorCount m) x

def runObservedBitLengths {d N : ℕ} {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {start : EuclideanSpace ℝ (Fin d)} (run : WolfeRun oracle start N) : Set ℕ :=
  {B | ∃ x, RunObservation run x ∧ ∃ z : ℚ, (z : ℝ) = x ∧ RatioCertificate.componentBits z = B}

end
end SPLP
