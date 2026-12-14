/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexMinorSolver
import SPLP.ComputedCorrectionComplete

namespace SPLP.Simplex
noncomputable section
open Encoding AffineGramSolver
variable {κ : Type} [DecidableEq κ]

/-- Finite relabeling of the actual rational weights returned by Bareiss
elimination and back substitution; inactive coordinates are set to zero. -/
def solverWeights {k n : ℕ} {A : Finset κ} (e : Option (Fin n) ≃ A)
    (P : Matrix (Fin (3*k+2)) (Option (Fin n)) ℤ) (i : κ) : ℝ :=
  if hi : i ∈ A then weights P (e.symm ⟨i,hi⟩) else 0

structure SolverData (k D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k))
    (p : κ → EuclideanSpace ℝ (Option (Coord k))) (A : Finset κ) where
  n : ℕ
  e : Option (Fin n) ≃ A
  P : Matrix (Fin (3*k+2)) (Option (Fin n)) ℤ
  size_eq : n+1=A.card
  size_bound : n ≤ 3*k+1
  input_bound : ∀ r j, (P r j).natAbs ≤ 2^(5000*(k+1)^6)
  input_eq : ∀ r j, (P r j : ℝ)=(D : ℝ)*p (e j).val (c r)
  independent : AffineIndependent ℝ (intColumns P)
  projection : AffineProjectionOn p A (solverWeights e P)
  register_bits : ∀ q, ProjectionRegister P D q → rationalBits q ≤ 10000000*(k+1)^10
  operations : projectionOperations (3*k+2) n ≤ 10000*(k+1)^3

theorem solverData_nonempty {k D : ℕ} {c : Fin (3*k+2) ≃ Option (Coord k)}
    {p : κ → EuclideanSpace ℝ (Option (Coord k))} {A : Finset κ}
    (h : SupportSolverCertificate k D c p A) : Nonempty (SolverData k D c p A) := by
  obtain ⟨n,e,P,z,hcard,hn,hb,he,hind,hproj,_,hall,hbits,hops⟩ := h
  have hw : ∀ i ∈ A, solverWeights e P i=z i := by
    intro i hi
    have hh := (hall z hproj).1 (e.symm ⟨i,hi⟩)
    simpa only [solverWeights,dif_pos hi,e.apply_symm_apply] using hh.symm
  exact ⟨⟨n,e,P,hcard,hn,hb,he,hind,hproj.congr_weights hw,hbits,hops⟩⟩

/-- Only finite index orders and scaled integer input representations are
selected. The projected vector is computed from each stored integer matrix. -/
structure SolverRoutine (k D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k))
    (p : κ → EuclideanSpace ℝ (Option (Coord k))) where
  data : ∀ A : Finset κ, A.Nonempty → SolverData k D c p A

def solverRoutineOfCertificates {k D : ℕ} {c : Fin (3*k+2) ≃ Option (Coord k)}
    {p : κ → EuclideanSpace ℝ (Option (Coord k))}
    (h : ∀ A : Finset κ, A.Nonempty → SupportSolverCertificate k D c p A) :
    SolverRoutine k D c p where
  data A hA := Classical.choice (solverData_nonempty (h A hA))

def SolverRoutine.project {k D : ℕ} {c : Fin (3*k+2) ≃ Option (Coord k)}
    {p : κ → EuclideanSpace ℝ (Option (Coord k))} (s : SolverRoutine k D c p)
    (A : Finset κ) : κ → ℝ :=
  if hA : A.Nonempty then solverWeights (s.data A hA).e (s.data A hA).P else 0

theorem SolverRoutine.project_spec {k D : ℕ} {c : Fin (3*k+2) ≃ Option (Coord k)}
    {p : κ → EuclideanSpace ℝ (Option (Coord k))} (s : SolverRoutine k D c p)
    (A : Finset κ) (hA : A.Nonempty) : AffineProjectionOn p A (s.project A) := by
  simpa only [SolverRoutine.project,dif_pos hA] using (s.data A hA).projection

theorem SolverRoutine.correction_spec {k D : ℕ} {c : Fin (3*k+2) ≃ Option (Coord k)}
    {p : κ → EuclideanSpace ℝ (Option (Coord k))} (s : SolverRoutine k D c p)
    (fuel : ℕ) (picks : List (Option κ)) (A : Finset κ) (w : κ → ℝ)
    (hfuel : A.card ≤ fuel) (hw : ∀ i ∈ A, 0 ≤ w i) (hs : ∑ i ∈ A, w i=1) :
    CorrectionPath (AffineProjectionOn p) A w
      (ComputedCorrection.execute s.project fuel picks A w).support
      (ComputedCorrection.execute s.project fuel picks A w).weights
      (ComputedCorrection.execute s.project fuel picks A w).path :=
  ComputedCorrection.execute_spec p s.project s.project_spec fuel picks A w hfuel hw hs

/-- The integer input preprocessing, actual rational solver and computed
correction are available for every internal labeling of every actual run. -/
theorem wolfe_run_solver_routine (k : ℕ) :
    ∃ (D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k)),
      0 < D ∧ D ≤ 2^(5000*(k+1)^6) ∧ ClearingCertificate k D ∧
      ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
        IsVertexLinopt (wolfeVertices k) o →
      ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N)
        (m : ℕ), m < N →
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (p : κ → EuclideanSpace ℝ (Option (Coord k))),
        Set.range p=insert (o (run.point m)) (run.corral m) → AffineIndependent ℝ p →
        Nonempty (SolverRoutine k D c p) := by
  obtain ⟨D,c,hD,hDb,hclear,hsolver⟩ := wolfe_run_minor_solver k
  refine ⟨D,c,hD,hDb,hclear,?_⟩
  intro o ho i N run m hm κ _ _ p hrange hp
  exact ⟨solverRoutineOfCertificates (hsolver o ho i N run m hm κ p hrange hp)⟩

end
end SPLP.Simplex
