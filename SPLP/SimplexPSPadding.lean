/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPFirstLevelPrefix

namespace SPLP.Simplex
noncomputable section

theorem start_ps_reference_theta (k : ℕ) (j : Fin k) :
    NegativePair.theta (p j) (s j)=Reset.theta (a j.val) (height (j.val+1)) (oscillation (j.val+1)) := by
  have hss : inner ℝ (s j) (s j)=(height (j.val+1))^2+16*(oscillation (j.val+1))^2 :=
    terminal_inner_same j true true
  have hps : inner ℝ (p j) (s j)=(height (j.val+1))^2-4*(oscillation (j.val+1))^2 := by
    rw [real_inner_comm,s_inner_p_same]
  unfold NegativePair.theta Reset.theta
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq (p j),← real_inner_self_eq_norm_sq (s j),
    hss,hps,p_inner_self_same]
  congr 1
  · ring
  · unfold Reset.E Reset.L; ring

theorem startPSReferencePoint_last (k : ℕ) :
    startPSReferencePoint (k+1) (Fin.last k)=psPoint k := by
  rw [startPSReferencePoint,NegativePair.point,start_ps_reference_theta,psPoint_formula]
  simp only [Fin.val_last,add_comm]

theorem pad_startPSReferencePoint (k : ℕ) (j : Fin k) :
    pad k (startPSReferencePoint k j)=startPSReferencePoint (k+1) j.castSucc := by
  simp only [startPSReferencePoint,NegativePair.point,start_ps_reference_theta,pad_add,pad_smul,pad_p,pad_s,Fin.val_castSucc]

theorem startPSIndices_last (k : ℕ) : startPSIndices (k+1) (Fin.last k)=psFullSupport k := by
  rw [psFullSupport_eq]
  change {newPIndex k,newSIndex k}={newSIndex k,newPIndex k}
  exact Finset.pair_comm _ _

theorem startPairIndices_last (k : ℕ) : startPairIndices (k+1) (Fin.last k)=replayFullSupport k ∅ := by
  rw [replayFullSupport_eq]
  simp only [Finset.image_empty]
  change {newRIndex k,newSIndex k}={newSIndex k,newRIndex k}
  exact Finset.pair_comm _ _

theorem prefix_startPSIndices (k : ℕ) (j : Fin k) :
    prefixFullSupport k (startPSIndices k j)=startPSIndices (k+1) j.castSucc := by
  simp [prefixFullSupport,startPSIndices,padIndex]

theorem prefix_startPairIndices (k : ℕ) (j : Fin k) :
    prefixFullSupport k (startPairIndices k j)=startPairIndices (k+1) j.castSucc := by
  simp [prefixFullSupport,startPairIndices,padIndex]

/-- Any actual projection on the padded p/s support has the required
prefix warm coefficients on its active labels. -/
theorem startPSNNLSWeights_pad (k : ℕ) (j : Fin k) :
    ∀ i∈prefixFullSupport k (startPSIndices k j),
      startPSNNLSWeights (k+1) j.castSucc i=prefixFullWarm k (startPSIndices k j) (startPSRefWeights k j) i := by
  apply prefixFullWarm_coefficients k _ _ (startPSRefWeights_projection k j)
  rw [prefix_startPSIndices]
  exact startPSNNLSWeights_projection (k+1) j.castSucc

end
end SPLP.Simplex
