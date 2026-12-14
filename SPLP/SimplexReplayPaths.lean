/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayCorrection
import SPLP.SimplexReplayPrices

namespace SPLP.Simplex
noncomputable section

theorem replay_support_injective {κ : Type} [DecidableEq κ] :
    Function.Injective (PairExtension.support (κ := κ)) := by
  intro A B he
  ext i
  have h := congrArg (fun C => some (some i)∈C) he
  simpa only [PairExtension.old_mem] using Eq.to_iff h

/-- Equality of the entire sets of allowed correction support paths, with
r and s appended at every projection, not just at completion. -/
theorem replay_correction_support_paths_iff (k : ℕ) (A B : Finset (Coord k))
    (w : Coord k → ℝ) (path : List (Finset (Coord k))) (hsum : ∑ i∈A,w i=1)
    {ρ : ℝ} (hρ : ρ∈Set.Ioo 0 1) :
    (∃ u,CorrectionPath (AffineProjectionOn (vertices k)) A w B u path) ↔
      ∃ U,CorrectionPath (AffineProjectionOn (replayFamily k))
        (PairExtension.support A) (PairExtension.weights ρ w)
        (PairExtension.support B) U (path.map PairExtension.support) := by
  constructor
  · rintro ⟨u,run⟩
    obtain ⟨σ,_,h⟩ := replay_correction_lifts k run hρ
    exact ⟨PairExtension.weights σ u,h⟩
  · rintro ⟨U,run⟩
    obtain ⟨b,u,σ,oldpath,_,h,hB,_,hpaths⟩ :=
      replay_correction_normalizes k run A rfl w hρ rfl hsum
    have hb : B=b := replay_support_injective hB
    have hp : path=oldpath := (List.map_injective_iff.mpr replay_support_injective) hpaths
    subst b
    subst oldpath
    exact ⟨u,h⟩

/-- The exact printed weights restricted to the replay support. -/
def replayNNLSWeight (k : ℕ) : Option (Option (Coord k)) → ℝ :=
  nnlsWeight (k+1) ∘ replayFamilyIndex k

theorem replayNNLSWeight_pos (k : ℕ) (i : Option (Option (Coord k))) : 0<replayNNLSWeight k i :=
  nnlsWeight_pos _ _

def replayNNLSWarm (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ) :
    Option (Option (Coord k)) → ℝ :=
  let z := weightedPoint (vertices k) A w
  Diagonal.weights (replayNNLSWeight k) (Projective.weights (Lift.scale (replayPoint k z))
    (PairExtension.weights (replayScale k z) w))

theorem replayNNLSWarm_point (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) :
    weightedPoint (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k))
      (PairExtension.support A) (replayNNLSWarm k A w)=
        Lift.spanPoint (replayPoint k (weightedPoint (vertices k) A w)) := by
  unfold replayNNLSWarm
  rw [Diagonal.weightedPoint_eq (replayNNLSWeight k) (replayNNLSWeight_pos k)]
  have hp := replay_weights_point k A w (replayScale k (weightedPoint (vertices k) A w))
  change weightedPoint _ _ _=Lift.spanPoint (replayPoint k _)
  rw [show replayPoint k (weightedPoint (vertices k) A w)=
    weightedPoint (replayFamily k) (PairExtension.support A)
      (PairExtension.weights (replayScale k (weightedPoint (vertices k) A w)) w) from hp.symm]
  exact Lift.weighted_lifted_point (replayFamily k) (PairExtension.weights_sum A w hs _)

/-- Full support-path equivalence for the actual printed weighted NNLS
corrections. The warm normalizations are those of the actual lifted points. -/
theorem replay_nnls_support_paths_iff (k : ℕ) (A B : Finset (Coord k))
    (w : Coord k → ℝ) (path : List (Finset (Coord k))) (hs : ∑ i∈A,w i=1) :
    (∃ u,CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (nnlsWeight k) (Lift.column ∘ vertices k)) Lift.target)
      A (Diagonal.weights (nnlsWeight k) (Projective.weights (Lift.scale (weightedPoint (vertices k) A w)) w))
      B u path) ↔
    ∃ U,CorrectionPath
      (LeastSquaresProjectionOn (Diagonal.columns (replayNNLSWeight k) (Lift.column ∘ replayFamily k)) Lift.target)
      (PairExtension.support A) (replayNNLSWarm k A w)
      (PairExtension.support B) U (path.map PairExtension.support) := by
  let z := weightedPoint (vertices k) A w
  have hρ := replayScale_bounds k (affine_weights_norm_pos k A w hs)
  have old := Lift.scaled_correction_support_paths_iff (vertices k) (nnlsWeight k)
    (nnlsWeight_pos k) A B w path hs (Lift.scale_pos z)
  have mid := replay_correction_support_paths_iff k A B w path hs hρ
  have new := Lift.scaled_correction_support_paths_iff (replayFamily k) (replayNNLSWeight k)
    (replayNNLSWeight_pos k) (PairExtension.support A) (PairExtension.support B)
    (PairExtension.weights (replayScale k z) w) (path.map PairExtension.support)
    (PairExtension.weights_sum A w hs _) (Lift.scale_pos (replayPoint k z))
  exact old.symm.trans (mid.trans new)

end
end SPLP.Simplex
