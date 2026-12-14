/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPrefixCorrection

namespace SPLP.Simplex
noncomputable section

theorem canonical_padded_eq (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ) :
    canonicalNNLSWeights (pad k ∘ vertices k) (nnlsWeight k) A a=
      canonicalNNLSWeights (vertices k) (nnlsWeight k) A a := by
  simp only [canonicalNNLSWeights,padded_weightedPoint,Lift.scale,padded_norm]

theorem prefixFullWarm_point (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (hs : ∑ i∈A,a i=1) :
    weightedPoint (nnlsColumns (k+1)) (prefixFullSupport k A) (prefixFullWarm k A a)=
      Lift.spanPoint (pad k (weightedPoint (vertices k) A a)) := by
  rw [prefixFullSupport,prefixFullWarm,Embedding.weightedPoint_image _ _ (padIndex_injective k),
    Embedding.weights_comp _ (padIndex_injective k),nnlsColumns_comp_pad,← canonical_padded_eq]
  rw [canonicalNNLSWeights_point _ _ (nnlsWeight_pos k) A a hs,padded_weightedPoint]

theorem prefixFullWarm_gradient (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (hs : ∑ i∈A,a i=1) (i : Coord (k+1)) :
    nnlsGradient (nnlsColumns (k+1)) Lift.target (prefixFullSupport k A) (prefixFullWarm k A a) i=
      nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) i := by
  unfold nnlsGradient
  rw [prefixFullWarm_point k A a hs]
  rfl

theorem prefixFullWarm_coefficients (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (ha : AffineProjectionOn (vertices k) A a) (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (prefixFullSupport k A) W) :
    ∀ i∈prefixFullSupport k A,W i=prefixFullWarm k A a i := by
  have hp := (Embedding.leastSquaresProjection_image_iff _ _ _ (padIndex_injective k) A W).mp hW
  rw [nnlsColumns_comp_pad] at hp
  have hind : AffineIndependent ℝ (pad k ∘ vertices k) :=
    (vertices_linearIndependent k).affineIndependent.map' (padTransfer k).map (padTransfer k).injective
  have hc := canonicalNNLSWeights_coefficients (pad k ∘ vertices k) hind
    (nnlsWeight k) (nnlsWeight_pos k) A a (padded_projection k A a ha) (W ∘ padIndex k) hp
  rw [canonical_padded_eq] at hc
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  rw [prefixFullWarm,Embedding.weights_apply _ (padIndex_injective k)]
  exact hc j hj

theorem prefixFullSupport_insert (k : ℕ) (A : Finset (Coord k)) (i : Coord k) :
    prefixFullSupport k (insert i A)=insert (padIndex k i) (prefixFullSupport k A) := Finset.image_insert _ _ _

theorem prefixFullWarm_insert (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (i : Coord k) (hi : i∉A) :
    prefixFullWarm k (insert i A) (Function.update a i 0)=
      Function.update (prefixFullWarm k A a) (padIndex k i) 0 := by
  rw [prefixFullWarm,canonicalNNLSWeights_insert _ _ A a i hi,
    Embedding.weights_update_zero _ (padIndex_injective k)]
  rfl

theorem pad_mem_prefixFullSupport (k : ℕ) (A : Finset (Coord k)) (i : Coord k) :
    padIndex k i∈prefixFullSupport k A ↔ i∈A := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact (padIndex_injective k he) ▸ hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩

end
end SPLP.Simplex
