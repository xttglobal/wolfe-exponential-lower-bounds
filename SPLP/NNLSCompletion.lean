/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSFinitePrefixes
import SPLP.NNLSCorrectionExistence
import SPLP.NNLSTraceRun

namespace SPLP
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
theorem NNLSTrace.completed_state {p : κ → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}
    {A B : Finset κ} {w u : κ → ℝ} {supports : List (Finset κ)} {paths : List (List (Finset κ))}
    (run : NNLSTrace p b A w B u supports paths)
    (hw : LeastSquaresProjectionOn p b A w) (hpos : ∀ i ∈ A, 0 < w i) :
    LeastSquaresProjectionOn p b B u ∧ ∀ i ∈ B, 0 < u i := by
  induction run with
  | nil => exact ⟨hw,hpos⟩
  | step major tail ih => exact ih major.output_projection.1 major.output_projection.2

/-- An arbitrary actual trace from a stable state has bounded length,
without assuming that its endpoint passes the stopping test. -/
theorem NNLSTrace.length_bound {p : κ → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}
    {A B : Finset κ} {w u : κ → ℝ} {supports : List (Finset κ)} {paths : List (List (Finset κ))}
    (run : NNLSTrace p b A w B u supports paths)
    (hw : LeastSquaresProjectionOn p b A w) (hpos : ∀ i ∈ A, 0 < w i) :
    supports.length < 2^Fintype.card κ := by
  obtain ⟨S,W,P,hS,hW,_,_,hstep,_,_⟩ := run.indexed
  have hs (m : ℕ) (hm : m ≤ supports.length) :
      LeastSquaresProjectionOn p b (S m) (W m) ∧ ∀ i ∈ S m, 0 < W m i := by
    by_cases hz : m=0
    · subst m; rw [hS,hW]; exact ⟨hw,hpos⟩
    · have he : m-1+1=m := by omega
      have h := (hstep (m-1) (by omega)).output_projection
      rwa [he] at h
  exact nnls_prefix_length_bound p b S W P supports.length (fun m hm => (hs m hm).1)
    (fun m hm => (hs m hm).2) hstep

/-- Every finite executed prefix can be continued to an actual stopping
state. This closes the gap between theorems about completed runs and
the algorithm with arbitrary legal choices before termination. -/
theorem NNLSTrace.complete_extension {p : κ → EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}
    {A B : Finset κ} {w u : κ → ℝ} {supports : List (Finset κ)} {paths : List (List (Finset κ))}
    (run : NNLSTrace p b A w B u supports paths)
    (hw : LeastSquaresProjectionOn p b A w) (hpos : ∀ i ∈ A, 0 < w i) :
    ∃ C v tailSupports tailPaths, NNLSTrace p b B u C v tailSupports tailPaths ∧
      ∀ i, 0 ≤ nnlsGradient p b C v i := by
  generalize hn : 2^Fintype.card κ-supports.length = n
  induction n using Nat.strong_induction_on generalizing B u supports paths with
  | h n ih =>
    by_cases hstop : ∀ i, 0 ≤ nnlsGradient p b B u i
    · exact ⟨B,u,[],[],.nil,hstop⟩
    · have hstate := run.completed_state hw hpos
      obtain ⟨B',u',path,hmajor⟩ := nnls_major_exists p b B u hstate.1 hstate.2 hstop
      have hnext : NNLSTrace p b B u B' u' [B'] [path] := .step hmajor .nil
      have hfull := run.append hnext
      have hlt : 2^Fintype.card κ-(supports++[B']).length < n := by
        have hb := run.length_bound hw hpos
        simp only [List.length_append,List.length_cons,List.length_nil] at *
        omega
      obtain ⟨C,v,ts,tp,htail,hterminal⟩ := ih _ hlt hfull rfl
      exact ⟨C,v,B'::ts,path::tp,.step hmajor htail,hterminal⟩

end
end SPLP
