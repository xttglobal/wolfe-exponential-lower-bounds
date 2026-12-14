/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexLastCorrection
import SPLP.WeightedLiftSupport

namespace SPLP.Simplex
noncomputable section

def lastNNLSWeight (k : ℕ) (i : Fin 3) : ℝ := nnlsWeight (k+1) (some (Fin.last k,i))

theorem lastNNLSWeight_pos (k : ℕ) (i : Fin 3) : 0<lastNNLSWeight k i := nnlsWeight_pos _ _

def printedLastWarm (k : ℕ) : Fin 3 → ℝ :=
  Diagonal.weights (lastNNLSWeight k)
    (Projective.weights (Lift.scale (psPoint k)) (lastWarmWeights k))

theorem printedLastWarm_point (k : ℕ) :
    weightedPoint (Diagonal.columns (lastNNLSWeight k) (Lift.column ∘ lastFamily k)) Finset.univ
      (printedLastWarm k)=Lift.spanPoint (psPoint k) := by
  unfold printedLastWarm
  rw [Diagonal.weightedPoint_eq (lastNNLSWeight k) (lastNNLSWeight_pos k),← lastWarmWeights_point k]
  exact Lift.weighted_lifted_point (lastFamily k) (lastWarmWeights_sum k)

/-- The printed weighted NNLS correction has exactly the two reference
projections, independently of projection and zero-deletion choices. -/
theorem last_nnls_correction_unique (k : ℕ)
    {B : Finset (Fin 3)} {W : Fin 3 → ℝ} {path : List (Finset (Fin 3))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (lastNNLSWeight k) (Lift.column ∘ lastFamily k)) Lift.target)
      Finset.univ (printedLastWarm k) B W path) : B=lastPair ∧ path.length=2 := by
  have he := Lift.scaled_correction_support_paths_iff (lastFamily k) (lastNNLSWeight k)
    (lastNNLSWeight_pos k) Finset.univ B (lastWarmWeights k) path
    (lastWarmWeights_sum k) (Lift.scale_pos (psPoint k))
  obtain ⟨z,hz⟩ := he.mpr ⟨W,run⟩
  exact ⟨(last_correction_unique k hz.to_minor).1,(last_correction_unique k hz.to_minor).2.1⟩

theorem last_nnls_correction_exists (k : ℕ) :
    ∃ (W : Fin 3 → ℝ) (path : List (Finset (Fin 3))),path.length=2 ∧ CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (lastNNLSWeight k) (Lift.column ∘ lastFamily k)) Lift.target)
      Finset.univ (printedLastWarm k) lastPair W path := by
  obtain ⟨path,hlen,hpath⟩ := (last_correction_exists k).exists_path
  have he := Lift.scaled_correction_support_paths_iff (lastFamily k) (lastNNLSWeight k)
    (lastNNLSWeight_pos k) Finset.univ lastPair (lastWarmWeights k) path
    (lastWarmWeights_sum k) (Lift.scale_pos (psPoint k))
  obtain ⟨W,hW⟩ := he.mp ⟨lastProjectionWeights,hpath⟩
  exact ⟨W,path,hlen,hW⟩

/-- The physical NNLS output is the actual lift of the r/s midpoint. -/
theorem last_nnls_output_point (k : ℕ)
    {B : Finset (Fin 3)} {W : Fin 3 → ℝ} {path : List (Finset (Fin 3))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (lastNNLSWeight k) (Lift.column ∘ lastFamily k)) Lift.target)
      Finset.univ (printedLastWarm k) B W path) :
    weightedPoint (Diagonal.columns (lastNNLSWeight k) (Lift.column ∘ lastFamily k)) B W=
      Lift.spanPoint (lastPoint k) := by
  have hB := (last_nnls_correction_unique k run).1
  have hX := run.output_projection
  rw [hB] at hX ⊢
  have h := Lift.weighted_projection_point_on (lastFamily k) lastPair lastProjectionWeights
    (last_pair_projection k) (lastNNLSWeight k) (lastNNLSWeight_pos k) W hX
  rwa [lastProjectionWeights_pair_point] at h

/-- Any actual completed reset NNLS correction gives precisely the p/s
iterate at which the next gradient comparison is made. -/
theorem reset_nnls_output_point (k : ℕ)
    {B : Finset (Option (Option (TerminalIndex k)))}
    {W : Option (Option (TerminalIndex k)) → ℝ}
    {path : List (Finset (Option (Option (TerminalIndex k))))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k)) Lift.target)
      Finset.univ (printedResetWarm k) B W path) :
    weightedPoint (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k)) B W=
      Lift.spanPoint (psPoint k) := by
  have hB := printed_reset_nnls_deletion k run
  have hX := run.output_projection
  rw [hB] at hX ⊢
  exact Lift.weighted_projection_point_on (resetFamily k) (resetPair k) (resetPairWeights k)
    (reset_pair_projection_certificate k) (resetNNLSWeight k) (resetNNLSWeight_pos k) W hX

theorem reset_nnls_output_coefficients (k : ℕ)
    {B : Finset (Option (Option (TerminalIndex k)))}
    {W : Option (Option (TerminalIndex k)) → ℝ}
    {path : List (Finset (Option (Option (TerminalIndex k))))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k)) Lift.target)
      Finset.univ (printedResetWarm k) B W path) :
    ∀ i∈resetPair k,W i=Lift.scale (psPoint k)*resetPairWeights k i/resetNNLSWeight k i := by
  have hX := run.output_projection
  rw [printed_reset_nnls_deletion k run] at hX
  exact Lift.weighted_projection_coefficients_on (resetFamily k)
    (resetFamily_linearIndependent k).affineIndependent (resetPair k) (resetPairWeights k)
    (reset_pair_projection_certificate k) (resetNNLSWeight k) (resetNNLSWeight_pos k) W hX

/-- The last warm vector keeps the preceding actual p and s coefficients
unchanged and inserts r with coefficient zero. -/
theorem printedLastWarm_from_reset (k : ℕ)
    {B : Finset (Option (Option (TerminalIndex k)))}
    {W : Option (Option (TerminalIndex k)) → ℝ}
    {path : List (Finset (Option (Option (TerminalIndex k))))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k)) Lift.target)
      Finset.univ (printedResetWarm k) B W path) :
    printedLastWarm k=![W (some none),0,W none] := by
  have hp := reset_nnls_output_coefficients k run (some none) (by simp [resetPair])
  have hs := reset_nnls_output_coefficients k run none (by simp [resetPair])
  rw [hp,hs]
  funext i
  fin_cases i <;> simp [printedLastWarm,Diagonal.weights,Projective.weights,lastWarmWeights,
    lastNNLSWeight,resetNNLSWeight,resetFamilyIndex,resetPairWeights,nnlsWeight]

/-- At every actual completed reset output, r is the unique negative-price
vertex of the full next-level input. -/
theorem reset_nnls_next_entering (k : ℕ)
    {B : Finset (Option (Option (TerminalIndex k)))}
    {W : Option (Option (TerminalIndex k)) → ℝ}
    {path : List (Finset (Option (Option (TerminalIndex k))))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k)) Lift.target)
      Finset.univ (printedResetWarm k) B W path) :
    let X := weightedPoint (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k)) B W
    inner ℝ (nnlsWeight (k+1) (newRIndex k) • Lift.column (vertices (k+1) (newRIndex k)))
      (X-Lift.target)<0 ∧
    ∀ i : Coord (k+1),i≠newRIndex k →
      inner ℝ (nnlsWeight (k+1) (newRIndex k) • Lift.column (vertices (k+1) (newRIndex k)))
        (X-Lift.target)<
      inner ℝ (nnlsWeight (k+1) i • Lift.column (vertices (k+1) i)) (X-Lift.target) := by
  dsimp only
  rw [reset_nnls_output_point k run]
  exact psPoint_unique_nnls_entering k

/-- Both clauses of the unchanged last-transition lemma on the literal
reference input; the accompanying results transfer its correction and next
insertion to the printed weighted NNLS execution. -/
theorem last_transition (k : ℕ) :
    nnlsPrice (k+1) (psPoint k) (newRIndex k)<0 ∧
    (∀ i : Coord (k+1),i≠newRIndex k →
      nnlsPrice (k+1) (psPoint k) (newRIndex k)<nnlsPrice (k+1) (psPoint k) i) ∧
    IsCorralAt {r (Fin.last k),s (Fin.last k)} (lastPoint k) ∧
    lastPoint k=(1/2:ℝ) • (r (Fin.last k)+s (Fin.last k)) ∧
    MinorCorrection (lastFamily k) Finset.univ (lastWarmWeights k) lastPair lastProjectionWeights 2 ∧
    (∀ B w z n,MinorCorrection (lastFamily k) Finset.univ w B z n →
      B=lastPair ∧ n=2 ∧ (∀ i∈lastPair,z i=lastProjectionWeights i) ∧
        weightedPoint (lastFamily k) B z=lastPoint k) := by
  refine ⟨(psPoint_unique_nnls_entering k).1,(psPoint_unique_nnls_entering k).2,?_,
    lastPoint_midpoint k,last_correction_exists k,fun _ _ _ _ => last_correction_unique k⟩
  rw [← lastPair_set]
  exact last_pair_corral k

end
end SPLP.Simplex
