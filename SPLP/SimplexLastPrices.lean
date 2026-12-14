/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexFirstTransition

namespace SPLP.Simplex
noncomputable section

/-- The actual completed p/s reset point. -/
def psPoint (k : ℕ) : Space (k+1) :=
  weightedPoint (resetFamily k) (resetPair k) (resetPairWeights k)

theorem psPoint_formula (k : ℕ) : psPoint k=
    (1-Reset.theta (a k) (height (k+1)) (oscillation (k+1))) • s (Fin.last k)+
      Reset.theta (a k) (height (k+1)) (oscillation (k+1)) • p (Fin.last k) :=
  resetPairWeights_point k

theorem new_r_inner_s (k : ℕ) : inner ℝ (r (Fin.last k)) (s (Fin.last k))=
    (height (k+1))^2-16*(oscillation (k+1))^2 := by
  simpa [terminalVertex,terminalMap,sub_eq_add_neg] using terminal_inner_same (Fin.last k) false true

theorem psPoint_norm_objective (k : ℕ) : ‖psPoint k‖^2=
    Reset.objective (a k) (height (k+1)) (oscillation (k+1)) (a k) 0
      (Reset.theta (a k) (height (k+1)) (oscillation (k+1))) := by
  have hsp : inner ℝ (s (Fin.last k)) (p (Fin.last k))=
      (height (k+1))^2-4*(oscillation (k+1))^2 := by
    rw [real_inner_comm]
    exact new_p_inner_s k
  rw [← real_inner_self_eq_norm_sq,psPoint_formula]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,conj_trivial,
    new_p_inner_self,new_s_inner_self,new_p_inner_s,hsp,Reset.objective]
  ring

theorem psPoint_norm_sq (k : ℕ) : ‖psPoint k‖^2=
    (height (k+1))^2+16*(oscillation (k+1))^2*Reset.L (a k) (height (k+1))/
      Reset.E (a k) (height (k+1)) (oscillation (k+1)) := by
  rw [psPoint_norm_objective,Reset.segment_objective_value (a_pos k)]

theorem old_inner_psPoint (k : ℕ) (x : Space k) :
    inner ℝ (pad k x) (psPoint k)=
      Reset.theta (a k) (height (k+1)) (oscillation (k+1))/2*inner ℝ x (optimum k) := by
  rw [psPoint_formula]
  simp only [inner_add_right,inner_smul_right,pad_inner_new_s,pad_inner_new_p,mul_zero,zero_add]
  ring

theorem old_psPoint_excess_pos (k : ℕ) (i : Coord k) :
    0 < inner ℝ (pad k (vertices k i)) (psPoint k)-‖psPoint k‖^2 := by
  rw [old_inner_psPoint,psPoint_norm_sq]
  obtain ⟨ha,ha1,hh,h63,hM⟩ := parameter_slack k
  have hh' : (height (k+1))^2<a k/16 := by
    have h := (div_lt_iff₀ ha).mp (hh.trans h63)
    linarith
  have hgap := (Reset.segment_excess_signs ha ha1 hh' hM).1
  have hθ := (Reset.theta_bounds (h := height (k+1)) ha hM).1
  have hv := mul_le_mul_of_nonneg_left (vertex_inner_optimum k i) (show
    0≤Reset.theta (a k) (height (k+1)) (oscillation (k+1))/2 by positivity)
  nlinarith only [hgap,hv]

theorem psPoint_pair_excess (k : ℕ) :
    inner ℝ (p (Fin.last k)) (psPoint k)-‖psPoint k‖^2=0 ∧
      inner ℝ (s (Fin.last k)) (psPoint k)-‖psPoint k‖^2=0 := by
  have hp := reset_pair_projection_certificate k
  have hn := affine_minimum_inner (affineSpan ℝ (maintainedSet (resetFamily k) (resetPair k)))
    (weightedPoint_mem_affineSpan hp.1) hp.2
  have hmem (i) (hi : i∈resetPair k) : resetFamily k i∈
      affineSpan ℝ (maintainedSet (resetFamily k) (resetPair k)) :=
    subset_affineSpan ℝ _ ⟨i,hi,rfl⟩
  constructor
  · exact sub_eq_zero.mpr (hn _ (hmem (some none) (by simp [resetPair])))
  · exact sub_eq_zero.mpr (hn _ (hmem none (by simp [resetPair])))

theorem r_psPoint_excess (k : ℕ) :
    inner ℝ (r (Fin.last k)) (psPoint k)-‖psPoint k‖^2=
      -32*(oscillation (k+1))^2*Reset.L (a k) (height (k+1))/
        Reset.E (a k) (height (k+1)) (oscillation (k+1)) := by
  rw [psPoint_norm_sq,psPoint_formula]
  simp only [inner_add_right,inner_smul_right,new_r_inner_p,new_r_inner_s,Reset.theta]
  have hE := (Reset.E_pos (h := height (k+1)) (M := oscillation (k+1)) (a_pos k)).ne'
  field_simp
  unfold Reset.E Reset.L
  ring

theorem r_psPoint_excess_neg (k : ℕ) :
    inner ℝ (r (Fin.last k)) (psPoint k)-‖psPoint k‖^2<0 := by
  rw [r_psPoint_excess]
  obtain ⟨ha,ha1,hh,h63,hM⟩ := parameter_slack k
  have hh' : (height (k+1))^2<a k/16 := by
    have h := (div_lt_iff₀ ha).mp (hh.trans h63)
    linarith
  exact (Reset.segment_excess_signs ha ha1 hh' hM).2

theorem psPoint_other_excess_nonneg (k : ℕ) (i : Coord (k+1)) (hi : i≠newRIndex k) :
    0 ≤ inner ℝ (vertices (k+1) i) (psPoint k)-‖psPoint k‖^2 := by
  rcases coord_old_or_new k i with ⟨j,rfl⟩ | rfl | he | rfl
  · rw [← pad_vertices]
    exact (old_psPoint_excess_pos k j).le
  · exact (psPoint_pair_excess k).1.ge
  · exact (hi he).elim
  · exact (psPoint_pair_excess k).2.ge

/-- The new r is the unique negative gradient and the unique entering
choice among every vertex of the full printed NNLS input. -/
theorem psPoint_unique_nnls_entering (k : ℕ) :
    nnlsPrice (k+1) (psPoint k) (newRIndex k)<0 ∧
      ∀ i : Coord (k+1),i≠newRIndex k →
        nnlsPrice (k+1) (psPoint k) (newRIndex k)<nnlsPrice (k+1) (psPoint k) i := by
  have hr := nnlsPrice_neg (k+1) (psPoint k) (newRIndex k) (r_psPoint_excess_neg k)
  exact ⟨hr,fun i hi => hr.trans_le (nnlsPrice_nonneg _ _ _ (psPoint_other_excess_nonneg k i hi))⟩

end
end SPLP.Simplex
