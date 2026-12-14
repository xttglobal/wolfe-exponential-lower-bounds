/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NNLSTraceTerminal

namespace SPLP.Simplex
noncomputable section

theorem terminalWeight_zero_off (k : ℕ) (i : Coord k) (hi : i∉terminalIndices k) :
    terminalWeight k i=0 := by
  have hn : ¬0<terminalWeight k i := fun h => hi ((terminalWeight_pos_iff k i).mp h)
  exact le_antisymm (le_of_not_gt hn) (terminalWeight_nonneg k i)

theorem terminalWeight_support_sum (k : ℕ) : ∑ i∈terminalIndices k,terminalWeight k i=1 := by
  calc
    _ = ∑ i,terminalWeight k i := Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => terminalWeight_zero_off k i hi)
    _ = 1 := terminalWeight_sum k

theorem terminalWeight_support_point (k : ℕ) :
    weightedPoint (vertices k) (terminalIndices k) (terminalWeight k)=optimum k := by
  calc
    _ = ∑ i,terminalWeight k i • vertices k i := Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => by rw [terminalWeight_zero_off k i hi,zero_smul])
    _ = optimum k := terminalWeight_combination k

theorem terminalWeight_projection (k : ℕ) :
    AffineProjectionOn (vertices k) (terminalIndices k) (terminalWeight k) := by
  apply affineProjectionOn_of_stationarity _ _ _ (terminalWeight_support_sum k) (a k)
  intro i hi
  rw [terminalWeight_support_point]
  exact terminal_inner_optimum k ⟨i,hi,rfl⟩

def paddedTerminalRefWeights (k : ℕ) : Coord (k+1) → ℝ :=
  Embedding.weights (padIndex k) (terminalWeight k)

theorem padded_terminal_projection (k : ℕ) :
    AffineProjectionOn (vertices (k+1)) (prefixFullSupport k (terminalIndices k))
      (paddedTerminalRefWeights k) := by
  rw [prefixFullSupport,Embedding.affineProjection_image_iff _ _ (padIndex_injective k),
    paddedTerminalRefWeights,Embedding.weights_comp _ (padIndex_injective k)]
  have he : vertices (k+1) ∘ padIndex k=pad k ∘ vertices k := by
    funext i
    exact (pad_vertices k i).symm
  rw [he]
  exact padded_projection k _ _ (terminalWeight_projection k)

theorem padded_terminal_point (k : ℕ) :
    weightedPoint (vertices (k+1)) (prefixFullSupport k (terminalIndices k)) (paddedTerminalRefWeights k)=
      pad k (optimum k) := by
  rw [prefixFullSupport,Embedding.weightedPoint_image _ _ (padIndex_injective k),
    paddedTerminalRefWeights,Embedding.weights_comp _ (padIndex_injective k)]
  have he : vertices (k+1) ∘ padIndex k=pad k ∘ vertices k := by
    funext i
    exact (pad_vertices k i).symm
  rw [he,padded_weightedPoint,terminalWeight_support_point]

/-- Any actual least-squares output on the padded old terminal support has
the precise physical point used by the first-transition oracle comparison. -/
theorem padded_terminal_nnls_point (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target
      (prefixFullSupport k (terminalIndices k)) W) :
    weightedPoint (nnlsColumns (k+1)) (prefixFullSupport k (terminalIndices k)) W=
      Lift.spanPoint (pad k (optimum k)) := by
  have h := Lift.weighted_projection_point_on (vertices (k+1)) _ _ (padded_terminal_projection k)
    (nnlsWeight (k+1)) (nnlsWeight_pos (k+1)) W hW
  rw [padded_terminal_point] at h
  exact h

end
end SPLP.Simplex
