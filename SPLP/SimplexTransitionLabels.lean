/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexTerminalProjection

namespace SPLP.Simplex
noncomputable section

theorem terminalMap_image (k : ℕ) : Finset.univ.image (terminalMap k)=terminalIndices k := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    rcases j with _ | ⟨j,b⟩
    · simp [terminalMap,terminalIndices]
    · cases b <;> simp [terminalMap,terminalIndices]
  · intro hi
    rcases i with _ | ⟨j,t⟩
    · exact Finset.mem_image.mpr ⟨none,Finset.mem_univ _,rfl⟩
    · fin_cases t
      · simp [terminalIndices] at hi
      · exact Finset.mem_image.mpr ⟨some (j,false),Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨some (j,true),Finset.mem_univ _,rfl⟩

def firstFamilyIndex (k : ℕ) : Option (TerminalIndex k) → Coord (k+1) := resetFamilyIndex k ∘ some

theorem firstFamilyIndex_injective (k : ℕ) : Function.Injective (firstFamilyIndex k) :=
  (resetFamilyIndex_injective k).comp (Option.some_injective _)

theorem firstFamily_indexed (k : ℕ) : firstFamily k=vertices (k+1) ∘ firstFamilyIndex k := by
  rw [firstFamily_eq,resetFamily_eq]
  rfl

def firstFullSupport (k : ℕ) : Finset (Coord (k+1)) := Finset.univ.image (firstFamilyIndex k)

theorem firstFullSupport_eq (k : ℕ) :
    firstFullSupport k=insert (newPIndex k) (prefixFullSupport k (terminalIndices k)) := by
  ext i
  constructor
  · intro hi
    obtain ⟨(_ | j),_,rfl⟩ := Finset.mem_image.mp hi
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨terminalMap k j,?_,rfl⟩
      rw [← terminalMap_image]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · intro hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_image.mpr ⟨none,Finset.mem_univ _,rfl⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      rw [← terminalMap_image] at hj
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image.mpr ⟨some l,Finset.mem_univ _,rfl⟩

theorem newP_not_prefix_terminal (k : ℕ) : newPIndex k∉prefixFullSupport k (terminalIndices k) := by
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  exact padIndex_ne_last k i 0 he

theorem nnlsColumns_comp_first (k : ℕ) : nnlsColumns (k+1) ∘ firstFamilyIndex k=
    Diagonal.columns (firstNNLSWeight k) (Lift.column ∘ firstFamily k) := by
  funext i
  simp only [nnlsColumns,Diagonal.columns,Function.comp_apply,firstFamily_indexed]
  rfl

def firstFullRefWeights (k : ℕ) : Coord (k+1) → ℝ :=
  Embedding.weights (firstFamilyIndex k) (firstCorralWeights k)

theorem first_full_projection (k : ℕ) :
    AffineProjectionOn (vertices (k+1)) (firstFullSupport k) (firstFullRefWeights k) := by
  rw [firstFullSupport,Embedding.affineProjection_image_iff _ _ (firstFamilyIndex_injective k),
    firstFullRefWeights,Embedding.weights_comp _ (firstFamilyIndex_injective k),← firstFamily_indexed]
  exact firstCorral_projection k

theorem first_full_weights_positive (k : ℕ) : ∀ i∈firstFullSupport k,0<firstFullRefWeights k i := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  rw [firstFullRefWeights,Embedding.weights_apply _ (firstFamilyIndex_injective k)]
  exact firstCorralWeights_pos k j

theorem first_full_point (k : ℕ) :
    weightedPoint (vertices (k+1)) (firstFullSupport k) (firstFullRefWeights k)=firstPoint k := by
  rw [firstFullSupport,Embedding.weightedPoint_image _ _ (firstFamilyIndex_injective k),
    firstFullRefWeights,Embedding.weights_comp _ (firstFamilyIndex_injective k),← firstFamily_indexed]
  exact firstCorralWeights_point k

def firstFullNNLSWeights (k : ℕ) : Coord (k+1) → ℝ :=
  canonicalNNLSWeights (vertices (k+1)) (nnlsWeight (k+1)) (firstFullSupport k) (firstFullRefWeights k)

theorem first_full_nnls_projection (k : ℕ) :
    LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (firstFullSupport k) (firstFullNNLSWeights k) :=
  canonicalNNLSWeights_projection _ _ (nnlsWeight_pos (k+1)) _ _ (first_full_projection k)

theorem first_full_nnls_coefficients (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W) :
    ∀ i∈firstFullSupport k,W i=firstFullNNLSWeights k i :=
  canonicalNNLSWeights_coefficients (vertices (k+1)) (vertices_linearIndependent (k+1)).affineIndependent
    (nnlsWeight (k+1)) (nnlsWeight_pos (k+1)) _ _ (first_full_projection k) W hW

theorem first_full_nnls_positive (k : ℕ) : ∀ i∈firstFullSupport k,0<firstFullNNLSWeights k i := by
  intro i hi
  exact div_pos (mul_pos (Lift.scale_pos _) (first_full_weights_positive k i hi)) (nnlsWeight_pos _ _)

theorem first_full_nnls_point (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (firstFullSupport k) W) :
    weightedPoint (nnlsColumns (k+1)) (firstFullSupport k) W=Lift.spanPoint (firstPoint k) := by
  have h := Lift.weighted_projection_point_on (vertices (k+1)) _ _ (first_full_projection k)
    (nnlsWeight (k+1)) (nnlsWeight_pos (k+1)) W hW
  rw [first_full_point] at h
  exact h

end
end SPLP.Simplex
