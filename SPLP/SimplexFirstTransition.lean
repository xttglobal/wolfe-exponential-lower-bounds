/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexFirstPrices
import SPLP.SimplexResetNNLS
import SPLP.WeightedLiftUniqueness

namespace SPLP.Simplex
noncomputable section

def firstWarmWeights (k : ℕ) : Option (TerminalIndex k) → ℝ
  | none => 0
  | some i => oldTerminalWeights k i

theorem firstWarmWeights_sum (k : ℕ) : ∑ i,firstWarmWeights k i=1 := by
  simpa only [Fintype.sum_option,firstWarmWeights,zero_add] using oldTerminalWeights_sum k

theorem firstWarmWeights_point (k : ℕ) : weightedPoint (firstFamily k) Finset.univ
    (firstWarmWeights k)=pad k (optimum k) := by
  simpa only [weightedPoint,Fintype.sum_option,firstWarmWeights,firstFamily,
    Reset.firstVertices,zero_smul,zero_add] using padded_terminal_combination k

theorem firstCorral_projection (k : ℕ) :
    AffineProjectionOn (firstFamily k) Finset.univ (firstCorralWeights k) := by
  obtain ⟨ι,hι,p,w,hr,_,_,_,_,_,hmin,_⟩ := first_corral k
  refine ⟨firstCorralWeights_sum k,?_⟩
  intro x hx
  change ‖∑ i,firstCorralWeights k i • firstFamily k i‖≤‖x‖
  rw [firstCorralWeights_point]
  apply hmin
  simpa only [maintainedSet_univ,firstFamily_range] using hx

/-- An actual first correction execution, accepting the unique affine
projection with all coefficients positive. -/
theorem first_correction_exists (k : ℕ) : MinorCorrection (firstFamily k) Finset.univ
    (firstWarmWeights k) Finset.univ (firstCorralWeights k) 1 :=
  .accept (firstCorral_projection k) (fun i _ => firstCorralWeights_pos k i)

/-- Every legal first correction keeps every old terminal vertex and p,
accepts its first projection, and has the printed coefficients. -/
theorem first_correction_unique (k : ℕ) {B : Finset (Option (TerminalIndex k))}
    {w z : Option (TerminalIndex k) → ℝ} {n : ℕ}
    (run : MinorCorrection (firstFamily k) Finset.univ w B z n) :
    B=Finset.univ ∧ n=1 ∧ z=firstCorralWeights k := by
  obtain ⟨ι,hι,p,w',hr,_,_,_,_,_,_,huniq⟩ := first_corral k
  have hU : ∀ x∈affineSpan ℝ (maintainedSet (firstFamily k) Finset.univ),
      ‖x‖≤‖weightedPoint (firstFamily k) Finset.univ (firstCorralWeights k)‖ →
      x=weightedPoint (firstFamily k) Finset.univ (firstCorralWeights k) := by
    change ∀ x∈affineSpan ℝ (maintainedSet (firstFamily k) Finset.univ),
      ‖x‖≤‖∑ i,firstCorralWeights k i • firstFamily k i‖ →
      x=∑ i,firstCorralWeights k i • firstFamily k i
    simpa only [maintainedSet_univ,firstFamily_range,firstCorralWeights_point] using huniq
  have hc := minorCorrection_forced_accept (firstFamily_affineIndependent k)
    (firstCorralWeights_sum k) (fun i _ => firstCorralWeights_pos k i) hU run
  exact ⟨hc.1,hc.2.1,funext (fun i => hc.2.2 i (Finset.mem_univ _))⟩

/-- The preceding corral contains exactly the old terminal vertices; p starts
with coefficient zero when its weighted NNLS correction begins. -/
def firstNNLSWeight (k : ℕ) : Option (TerminalIndex k) → ℝ := fun i => resetNNLSWeight k (some i)

def printedFirstWarm (k : ℕ) : Option (TerminalIndex k) → ℝ :=
  Diagonal.weights (firstNNLSWeight k)
    (Projective.weights (Lift.scale (pad k (optimum k))) (firstWarmWeights k))

theorem printedFirstWarm_point (k : ℕ) :
    weightedPoint (Diagonal.columns (firstNNLSWeight k) (Lift.column ∘ firstFamily k)) Finset.univ
      (printedFirstWarm k)=Lift.spanPoint (pad k (optimum k)) := by
  unfold printedFirstWarm
  rw [Diagonal.weightedPoint_eq (firstNNLSWeight k) (fun i => resetNNLSWeight_pos k (some i)),← firstWarmWeights_point k]
  exact Lift.weighted_lifted_point (firstFamily k) (firstWarmWeights_sum k)

theorem first_nnls_correction_unique (k : ℕ)
    {B : Finset (Option (TerminalIndex k))} {W : Option (TerminalIndex k) → ℝ}
    {path : List (Finset (Option (TerminalIndex k)))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (firstNNLSWeight k) (Lift.column ∘ firstFamily k)) Lift.target)
      Finset.univ (printedFirstWarm k) B W path) : B=Finset.univ ∧ path.length=1 := by
  have he := Lift.scaled_correction_support_paths_iff (firstFamily k) (firstNNLSWeight k)
    (fun i => resetNNLSWeight_pos k (some i)) Finset.univ B (firstWarmWeights k) path
    (firstWarmWeights_sum k) (Lift.scale_pos (pad k (optimum k)))
  obtain ⟨z,hz⟩ := he.mpr ⟨W,run⟩
  exact ⟨(first_correction_unique k hz.to_minor).1,(first_correction_unique k hz.to_minor).2.1⟩

theorem first_nnls_correction_exists (k : ℕ) :
    ∃ (W : Option (TerminalIndex k) → ℝ) (path : List (Finset (Option (TerminalIndex k)))),
      path.length=1 ∧ CorrectionPath
        (LeastSquaresProjectionOn (Diagonal.columns (firstNNLSWeight k) (Lift.column ∘ firstFamily k)) Lift.target)
        Finset.univ (printedFirstWarm k) Finset.univ W path := by
  obtain ⟨path,hlen,hpath⟩ := (first_correction_exists k).exists_path
  have he := Lift.scaled_correction_support_paths_iff (firstFamily k) (firstNNLSWeight k)
    (fun i => resetNNLSWeight_pos k (some i)) Finset.univ Finset.univ (firstWarmWeights k) path
    (firstWarmWeights_sum k) (Lift.scale_pos (pad k (optimum k)))
  obtain ⟨W,hW⟩ := he.mp ⟨firstCorralWeights k,hpath⟩
  exact ⟨W,path,hlen,hW⟩

/-- Every actual completed NNLS first correction has the physical iterate
used in the full-input price comparison, independent of projection choices. -/
theorem first_nnls_output_point (k : ℕ)
    {B : Finset (Option (TerminalIndex k))} {W : Option (TerminalIndex k) → ℝ}
    {path : List (Finset (Option (TerminalIndex k)))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (firstNNLSWeight k) (Lift.column ∘ firstFamily k)) Lift.target)
      Finset.univ (printedFirstWarm k) B W path) :
    weightedPoint (Diagonal.columns (firstNNLSWeight k) (Lift.column ∘ firstFamily k)) B W=
      Lift.spanPoint (firstPoint k) := by
  have hB := (first_nnls_correction_unique k run).1
  have hX : LeastSquaresProjectionOn
      (Diagonal.columns (firstNNLSWeight k) (Lift.column ∘ firstFamily k)) Lift.target B W :=
    run.output_projection
  rw [hB] at hX ⊢
  obtain ⟨ι,hι,p,w,hr,_,_,_,_,_,hmin,_⟩ := first_corral k
  have hm : ∀ x∈affineSpan ℝ (Set.range (firstFamily k)),‖firstPoint k‖≤‖x‖ := by
    simpa only [firstFamily_range] using hmin
  exact Lift.weighted_projection_point (firstFamily k) (firstCorralWeights k)
    (firstCorralWeights_sum k) (firstCorralWeights_point k) hm (firstNNLSWeight k)
    (fun i => resetNNLSWeight_pos k (some i)) W hX

/-- Both clauses of the manuscript's first-transition lemma, on the actual
reference family and its printed weighted NNLS correction and entering rule. -/
theorem first_transition (k : ℕ) :
    IsCorralAt (insert (p (Fin.last k)) (pad k '' terminalSet k)) (firstPoint k) ∧
    MinorCorrection (firstFamily k) Finset.univ (firstWarmWeights k) Finset.univ (firstCorralWeights k) 1 ∧
    (∀ B w z n,MinorCorrection (firstFamily k) Finset.univ w B z n →
      B=Finset.univ ∧ n=1 ∧ z=firstCorralWeights k) ∧
    nnlsPrice (k+1) (firstPoint k) (newSIndex k)<0 ∧
    (∀ i : Coord (k+1),i≠newSIndex k →
      nnlsPrice (k+1) (firstPoint k) (newSIndex k)<nnlsPrice (k+1) (firstPoint k) i) :=
  ⟨first_corral k,first_correction_exists k,fun _ _ _ _ => first_correction_unique k,
    (firstPoint_unique_nnls_entering k).1,(firstPoint_unique_nnls_entering k).2⟩

/-- Unique next entering vertex, evaluated at the output of any actual
printed weighted NNLS correction rather than at an assumed reference point. -/
theorem first_nnls_next_entering (k : ℕ)
    {B : Finset (Option (TerminalIndex k))} {W : Option (TerminalIndex k) → ℝ}
    {path : List (Finset (Option (TerminalIndex k)))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (firstNNLSWeight k) (Lift.column ∘ firstFamily k)) Lift.target)
      Finset.univ (printedFirstWarm k) B W path) :
    let X := weightedPoint (Diagonal.columns (firstNNLSWeight k) (Lift.column ∘ firstFamily k)) B W
    inner ℝ (nnlsWeight (k+1) (newSIndex k) • Lift.column (vertices (k+1) (newSIndex k)))
      (X-Lift.target)<0 ∧
    ∀ i : Coord (k+1),i≠newSIndex k →
      inner ℝ (nnlsWeight (k+1) (newSIndex k) • Lift.column (vertices (k+1) (newSIndex k)))
        (X-Lift.target)<
      inner ℝ (nnlsWeight (k+1) i • Lift.column (vertices (k+1) i)) (X-Lift.target) := by
  dsimp only
  rw [first_nnls_output_point k run]
  exact firstPoint_unique_nnls_entering k

end
end SPLP.Simplex
