/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetExistence
import SPLP.SimplexFirstCorral
import SPLP.SimplexWeights
import SPLP.LiftScaling

namespace SPLP.Simplex
noncomputable section

theorem resetPair_set (k : ℕ) : maintainedSet (resetFamily k) (resetPair k)=
    {p (Fin.last k),s (Fin.last k)} := by
  ext x
  simp [maintainedSet,resetPair,resetFamily,Reset.resetVertices,or_comm,eq_comm]

/-- All complete weighted lifted NNLS corrections have the same p/s output
support. This quantifies over every positive diagonal scaling, every positive
warm normalization, every projection choice, and both deletion conventions. -/
theorem reset_nnls_deletion (k : ℕ) (ω : Option (Option (TerminalIndex k)) → ℝ)
    (hω : ∀ i,0<ω i) {ρ : ℝ} (hρ : 0<ρ)
    {B : Finset (Option (Option (TerminalIndex k)))}
    {W : Option (Option (TerminalIndex k)) → ℝ}
    {path : List (Finset (Option (Option (TerminalIndex k))))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns ω (Lift.column ∘ resetFamily k)) Lift.target)
      Finset.univ (Diagonal.weights ω (Projective.weights ρ (resetWarmWeights k))) B W path) :
    B=resetPair k := by
  have he := Lift.scaled_correction_support_paths_iff (resetFamily k) ω hω Finset.univ B
    (resetWarmWeights k) path (resetWarmWeights_sum k) hρ
  obtain ⟨w,hw⟩ := he.mpr ⟨W,run⟩
  exact reset_deletes_all_old k hw.to_minor

/-- The weighted NNLS reset actually has a two-projection execution using
 simultaneous deletion of the tied old vertices. -/
theorem reset_nnls_exists (k : ℕ) (ω : Option (Option (TerminalIndex k)) → ℝ)
    (hω : ∀ i,0<ω i) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ (W : Option (Option (TerminalIndex k)) → ℝ)
      (path : List (Finset (Option (Option (TerminalIndex k))))),path.length=2 ∧
      CorrectionPath
        (LeastSquaresProjectionOn (Diagonal.columns ω (Lift.column ∘ resetFamily k)) Lift.target)
        Finset.univ (Diagonal.weights ω (Projective.weights ρ (resetWarmWeights k)))
        (resetPair k) W path := by
  obtain ⟨path,hlen,hpath⟩ := (reset_correction_exists k).exists_path
  have he := Lift.scaled_correction_support_paths_iff (resetFamily k) ω hω Finset.univ (resetPair k)
    (resetWarmWeights k) path (resetWarmWeights_sum k) hρ
  obtain ⟨W,hW⟩ := he.mp ⟨resetPairWeights k,hpath⟩
  exact ⟨W,path,hlen,hW⟩

/-- Every clause of deletion of the entire old corral, on the literal
reference input and its weighted NNLS lifts. The warm point is the proved
completed first corral with exactly zero coefficient on the entering s. -/
theorem deletion_of_entire_old_corral (k : ℕ) :
    IsCorralAt (insert (p (Fin.last k)) (pad k '' terminalSet k)) (firstPoint k) ∧
    weightedPoint (resetFamily k) Finset.univ (resetWarmWeights k)=firstPoint k ∧
    resetWarmWeights k none=0 ∧
    MinorCorrection (resetFamily k) Finset.univ (resetWarmWeights k)
      (resetPair k) (resetPairWeights k) 2 ∧
    IsCorralAt {p (Fin.last k),s (Fin.last k)}
      (weightedPoint (resetFamily k) (resetPair k) (resetPairWeights k)) ∧
    (∀ B w n,MinorCorrection (resetFamily k) Finset.univ (resetWarmWeights k) B w n →
      B=resetPair k ∧ (∀ i∈B,w i=resetPairWeights k i) ∧
      weightedPoint (resetFamily k) B w=
        weightedPoint (resetFamily k) (resetPair k) (resetPairWeights k) ∧
      IsCorralAt (maintainedSet (resetFamily k) B) (weightedPoint (resetFamily k) B w)) ∧
    (∀ (ω : Option (Option (TerminalIndex k)) → ℝ), (∀ i,0<ω i) →
      ∀ ρ : ℝ,0<ρ →
      ∀ B W path,CorrectionPath
        (LeastSquaresProjectionOn (Diagonal.columns ω (Lift.column ∘ resetFamily k)) Lift.target)
        Finset.univ (Diagonal.weights ω (Projective.weights ρ (resetWarmWeights k))) B W path →
        B=resetPair k) := by
  refine ⟨first_corral k,resetWarmWeights_point k,resetWarmWeights_new_s k,
    reset_correction_exists k,?_,fun _ _ _ => reset_completed_output k,
    fun ω hω _ hρ _ _ _ => reset_nnls_deletion k ω hω hρ⟩
  rw [← resetPair_set]
  exact reset_pair_corral k

/-- The warm vector is the actual lifted first corral, with the literal
printed diagonal weights and the norm-dependent NNLS normalization. -/
def printedResetWarm (k : ℕ) : Option (Option (TerminalIndex k)) → ℝ :=
  Diagonal.weights (resetNNLSWeight k)
    (Projective.weights (Lift.scale (firstPoint k)) (resetWarmWeights k))

theorem printedResetWarm_point (k : ℕ) :
    weightedPoint (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k))
      Finset.univ (printedResetWarm k)=Lift.spanPoint (firstPoint k) := by
  unfold printedResetWarm
  rw [Diagonal.weightedPoint_eq _ (resetNNLSWeight_pos k),← resetWarmWeights_point k]
  exact Lift.weighted_lifted_point (resetFamily k) (resetWarmWeights_sum k)

/-- The deletion conclusion for the manuscript's exact weighted
NNLS input, initialized at its actual preceding completed iterate. -/
theorem printed_reset_nnls_deletion (k : ℕ)
    {B : Finset (Option (Option (TerminalIndex k)))}
    {W : Option (Option (TerminalIndex k)) → ℝ}
    {path : List (Finset (Option (Option (TerminalIndex k))))}
    (run : CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k)) Lift.target)
      Finset.univ (printedResetWarm k) B W path) : B=resetPair k :=
  reset_nnls_deletion k (resetNNLSWeight k) (resetNNLSWeight_pos k) (Lift.scale_pos _) run

theorem printed_reset_nnls_exists (k : ℕ) :
    ∃ (W : Option (Option (TerminalIndex k)) → ℝ)
      (path : List (Finset (Option (Option (TerminalIndex k))))),path.length=2 ∧
      CorrectionPath
        (LeastSquaresProjectionOn (Diagonal.columns (resetNNLSWeight k) (Lift.column ∘ resetFamily k)) Lift.target)
        Finset.univ (printedResetWarm k) (resetPair k) W path :=
  reset_nnls_exists k (resetNNLSWeight k) (resetNNLSWeight_pos k) (Lift.scale_pos _)

end
end SPLP.Simplex
