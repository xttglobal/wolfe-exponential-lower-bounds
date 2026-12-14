/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexSeparatedEntering
import SPLP.WolfePullback

namespace SPLP.Simplex
noncomputable section

def padTransfer (k : ℕ) : AffineNormTransfer (Space k) (Space (k+1)) where
  map := (padLinear k).toAffineMap
  scale := 1
  offset := 0
  scale_pos := by norm_num
  inner_eq x y := by
    change inner ℝ (pad k x) (pad k y)=1*inner ℝ x y+0
    simpa using pad_inner k x y

theorem padded_projection (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (ha : AffineProjectionOn (vertices k) A a) :
    AffineProjectionOn (pad k ∘ vertices k) A a :=
  ((padTransfer k).projection_iff (vertices k) A a).mpr ha

theorem padded_weightedPoint (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ) :
    weightedPoint (pad k ∘ vertices k) A a=pad k (weightedPoint (vertices k) A a) := by
  change (∑ i∈A,a i • padLinear k (vertices k i))=padLinear k (∑ i∈A,a i • vertices k i)
  simp only [map_sum,map_smul]

/-- Every complete NNLS correction on old labels survives padding with
the same support path. The proof covers every permitted deletion history. -/
theorem padded_nnls_paths_iff (k : ℕ) (A B : Finset (Coord k)) (a : Coord k → ℝ)
    (path : List (Finset (Coord k))) (hs : ∑ i∈A,a i=1) :
    (∃ U,CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target) A
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) B U path) ↔
    ∃ V,CorrectionPath (LeastSquaresProjectionOn
      (Diagonal.columns (nnlsWeight k) (Lift.column ∘ (pad k ∘ vertices k))) Lift.target) A
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) B V path := by
  have old := Lift.scaled_correction_support_paths_iff (vertices k) (nnlsWeight k)
    (nnlsWeight_pos k) A B a path hs (Lift.scale_pos (weightedPoint (vertices k) A a))
  have new := Lift.scaled_correction_support_paths_iff (pad k ∘ vertices k) (nnlsWeight k)
    (nnlsWeight_pos k) A B a path hs (Lift.scale_pos (weightedPoint (vertices k) A a))
  have middle : (∃ u,CorrectionPath (AffineProjectionOn (vertices k)) A a B u path) ↔
      ∃ u,CorrectionPath (AffineProjectionOn (pad k ∘ vertices k)) A a B u path := by
    exact exists_congr (fun u => ((padTransfer k).correctionPath_iff (vertices k) A B a u path).symm)
  exact old.symm.trans (middle.trans new)

def prefixFullSupport (k : ℕ) (A : Finset (Coord k)) : Finset (Coord (k+1)) := A.image (padIndex k)

def prefixFullWarm (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ) : Coord (k+1) → ℝ :=
  Embedding.weights (padIndex k) (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a)

theorem nnlsColumns_comp_pad (k : ℕ) : nnlsColumns (k+1) ∘ padIndex k=
    Diagonal.columns (nnlsWeight k) (Lift.column ∘ (pad k ∘ vertices k)) := by
  funext i
  simp only [nnlsColumns,Function.comp_apply,Diagonal.columns,nnlsWeight_pad,pad_vertices]

/-- Padding is now expressed with the full next-level input's labels and
columns, including the exact actual coefficient vector supplied to the
correction and the entire minor-support list. -/
theorem prefix_nnls_full_paths_iff (k : ℕ) (A B : Finset (Coord k)) (a : Coord k → ℝ)
    (path : List (Finset (Coord k))) (hs : ∑ i∈A,a i=1) :
    (∃ U,CorrectionPath (LeastSquaresProjectionOn (nnlsColumns k) Lift.target) A
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) B U path) ↔
    ∃ V,CorrectionPath (LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target)
      (prefixFullSupport k A) (prefixFullWarm k A a) (prefixFullSupport k B)
      V (path.map (prefixFullSupport k)) := by
  have he (C : Finset (Coord k)) (W : Coord (k+1) → ℝ) :
      LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (C.image (padIndex k)) W ↔
      LeastSquaresProjectionOn (Diagonal.columns (nnlsWeight k) (Lift.column ∘ (pad k ∘ vertices k)))
        Lift.target C (W ∘ padIndex k) := by
    rw [Embedding.leastSquaresProjection_image_iff _ _ _ (padIndex_injective k),nnlsColumns_comp_pad]
  have emb := Embedding.correction_support_paths_image_iff (padIndex k) (padIndex_injective k) he
    A B (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) path
  exact (padded_nnls_paths_iff k A B a path hs).trans emb

end
end SPLP.Simplex
