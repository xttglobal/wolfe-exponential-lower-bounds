/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexSolverRoutine
import SPLP.ComputedCorrectionTrace
import SPLP.SimplexRatioTrace
import SPLP.SimplexOracleScan
import SPLP.SimplexAllStartPolicy

namespace SPLP.Simplex
noncomputable section
open Encoding

theorem wolfe_scan_matches_entering (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m < N)
    (first : Option (Coord k)) : PriceScan.oracle (wolfeVertices k) first (run.point m)=o (run.point m) := by
  obtain ⟨j,hj,_,hu⟩ := wolfe_all_start_unique_entering k i ho run m hm
  have hs := wolfe_scan_oracle_spec k first (run.point m)
  obtain ⟨l,hl⟩ := hs.1
  by_cases he : l=j
  · exact hl.symm.trans ((congrArg (wolfeVertices k) he).trans hj.symm)
  · have hh := hs.2 j
    have ht := hu l he
    rw [← hl,← hj] at hh
    exact (not_lt_of_ge hh ht).elim

theorem wolfe_scan_terminal (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (first : Option (Coord k)) :
    ‖run.point N‖^2 ≤ inner ℝ (PriceScan.oracle (wolfeVertices k) first (run.point N)) (run.point N) := by
  obtain ⟨j,hj⟩ := (wolfe_scan_oracle_spec k first (run.point N)).1
  rw [← hj]
  exact run.terminal.trans ((ho (run.point N)).2 j)

theorem SolverRoutine.run_trace_bits (k D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k))
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) (i : Option (Coord k)) {N : ℕ}
    (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) (hm : m < N)
    (κ : Type) [Fintype κ] [DecidableEq κ]
    (p : κ → EuclideanSpace ℝ (Option (Coord k))) (w : κ → ℝ)
    (hrange : Set.range p=insert (o (run.point m)) (run.corral m))
    (hp : AffineIndependent ℝ p) (hw0 : ∀ j, 0 ≤ w j) (hs : ∑ j, w j=1)
    (hw : weightedPoint p Finset.univ w=run.point m)
    (hz : ∀ j, p j=o (run.point m) → w j=0)
    (s : SolverRoutine k D c p) (picks : List (Option κ))
    (hlen : (ComputedCorrection.execute s.project (Fintype.card κ) picks Finset.univ w).path.length=run.minorCount m)
    {x : ℝ} (hx : x ∈ (ComputedCorrection.execute s.project (Fintype.card κ) picks Finset.univ w).ratioTrace) :
    ∃ q : ℚ, (q : ℝ)=x ∧ rationalBits q ≤ 8000000000*(k+1)^10+3 := by
  obtain ⟨C,v,hvisit,hx⟩ := ComputedCorrection.trace_visited_stage p s.project s.project_spec
    (Fintype.card κ) picks Finset.univ w (by simp) (fun j _ => hw0 j) hs hx
  rw [hlen] at hvisit
  exact wolfe_ratio_trace_bits k ho i run m hm κ p w hrange hp hw0 hs hw hz _ _ C v hvisit
    (s.project C) (s.project_spec C hvisit.nonempty) hx

/-- A concrete correction program realizes the whole actual major cycle,
including its internal projection count, endpoint and corral, with bounded
arithmetic traces. SolverData separately certifies every projection register. -/
def MajorRoutineRealizes (k D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k))
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    {i : Option (Coord k)} {N : ℕ} (run : WolfeRun o (wolfeVertices k i) N) (m : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (p : κ → EuclideanSpace ℝ (Option (Coord k))) (w : κ → ℝ)
    (s : SolverRoutine k D c p) (picks : List (Option κ)),
    Set.range p=insert (o (run.point m)) (run.corral m) ∧ AffineIndependent ℝ p ∧
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j=1) ∧ weightedPoint p Finset.univ w=run.point m ∧
    (∀ j, p j=o (run.point m) → w j=0) ∧ (∀ j, p j≠o (run.point m) → 0 < w j) ∧
    let r := ComputedCorrection.execute s.project (Fintype.card κ) picks Finset.univ w
    r.path.length=run.minorCount m ∧
    CorrectionPath (AffineProjectionOn p) Finset.univ w r.support r.weights r.path ∧
    maintainedSet p r.support=run.corral (m+1) ∧ weightedPoint p r.support r.weights=run.point (m+1) ∧
    (∀ x ∈ r.ratioTrace, ∃ q : ℚ, (q : ℝ)=x ∧ rationalBits q ≤ 8000000000*(k+1)^10+3) ∧
    oracleOperations (3*k+2) (3*k+2)+correctionOperations (3*k+2) r.path ≤ 50000*(k+1)^4

/-- Uniform implementation of all actual runs on the literal simplex,
with the same preprocessing D, under every permitted deletion policy. -/
theorem wolfe_computed_implementation (k : ℕ) :
    ∃ (D : ℕ) (c : Fin (3*k+2) ≃ Option (Coord k)),
      0 < D ∧ D ≤ 2^(5000*(k+1)^6) ∧ ClearingCertificate k D ∧
      ∀ (o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))),
        IsVertexLinopt (wolfeVertices k) o →
      ∀ (i : Option (Coord k)) (N : ℕ) (run : WolfeRun o (wolfeVertices k i) N)
        (m : ℕ), m < N → MajorRoutineRealizes k D c run m := by
  obtain ⟨D,c,hD,hDb,hclear,hroutines⟩ := wolfe_run_solver_routine k
  refine ⟨D,c,hD,hDb,hclear,?_⟩
  intro o ho i N run m hm
  obtain ⟨_,κ,hκ,hdec,p,w,B,u,hrange,hp,hw0,hs,hw,hz,hpos,hminor,hB,hu⟩ := run.step m hm
  obtain ⟨s⟩ := hroutines o ho i N run m hm κ p hrange hp
  obtain ⟨path,hlen,hpath⟩ := hminor.exists_path
  obtain ⟨picks,hout,houtpath,houtweights⟩ := ComputedCorrection.execute_reproduces p hp s.project
    s.project_spec hpath (Fintype.card κ) (by rw [hlen];simpa using hminor.projection_count.2)
    w (fun _ _ => rfl) (fun j _ => hw0 j)
  have hcount : (ComputedCorrection.execute s.project (Fintype.card κ) picks Finset.univ w).path.length=run.minorCount m :=
    (congrArg List.length houtpath).trans hlen
  have hcomputed := s.correction_spec (Fintype.card κ) picks Finset.univ w (by simp)
    (fun j _ => hw0 j) hs
  refine ⟨κ,hκ,hdec,p,w,s,picks,hrange,hp,hw0,hs,hw,hz,hpos,hcount,hcomputed,?_,?_,?_,?_⟩
  · rw [hout];exact hB
  · rw [hout,← hu]
    exact Finset.sum_congr rfl (fun j hj => by rw [houtweights j hj])
  · intro x hx
    exact s.run_trace_bits k D c ho i run m hm κ p w hrange hp hw0 hs hw hz picks hcount hx
  · apply correction_cycle_operations k p hp _ hcomputed
    intro x hx
    rw [hrange] at hx
    rcases hx with hx | hx
    · rw [hx];exact (ho _).1
    · exact run.corral_subset_input (Set.mem_range_self i) (fun y => (ho y).1) hm.le hx

end
end SPLP.Simplex
