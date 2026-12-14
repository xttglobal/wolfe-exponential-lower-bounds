/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexFirstCorral
import SPLP.SimplexNNLSPrice

namespace SPLP.Simplex
noncomputable section

theorem new_r_inner_p (k : ℕ) : inner ℝ (r (Fin.last k)) (p (Fin.last k))=
    (height (k+1))^2+4*(oscillation (k+1))^2 := by
  rw [real_inner_comm]
  simp only [p,Fin.val_last,← pad_optimum,r]
  simp only [inner_add_left,inner_add_right,inner_smul_left]
  simp only [pad_inner_last,EuclideanSpace.inner_single_left,conj_trivial]
  simp
  ring

theorem firstPoint_norm_objective (k : ℕ) : ‖firstPoint k‖^2=
    Reset.firstObjective (a k) (height (k+1)) (oscillation (k+1))
      (Reset.firstT (a k) (height (k+1)) (oscillation (k+1))) := by
  have hoo : inner ℝ (pad k (optimum k)) (pad k (optimum k))=a k := by
    rw [pad_inner,real_inner_self_eq_norm_sq,optimum_norm_sq]
  have hop : inner ℝ (pad k (optimum k)) (p (Fin.last k))=a k/2 := by
    rw [pad_inner_new_p,real_inner_self_eq_norm_sq,optimum_norm_sq]
  have hpo : inner ℝ (p (Fin.last k)) (pad k (optimum k))=a k/2 := by
    rw [real_inner_comm]
    exact hop
  rw [← real_inner_self_eq_norm_sq]
  simp only [firstPoint,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    conj_trivial,hoo,hop,hpo,new_p_inner_self,Reset.firstObjective]
  ring

theorem firstPoint_norm_sq (k : ℕ) : ‖firstPoint k‖^2=
    a k-a k*Reset.firstT (a k) (height (k+1)) (oscillation (k+1))/2 := by
  rw [firstPoint_norm_objective,Reset.firstObjective_value (a_pos k)]

theorem old_inner_firstPoint (k : ℕ) (x : Space k) :
    inner ℝ (pad k x) (firstPoint k)=
      (1-Reset.firstT (a k) (height (k+1)) (oscillation (k+1))/2)*inner ℝ x (optimum k) := by
  simp only [firstPoint,inner_add_right,inner_smul_right,pad_inner,pad_inner_new_p]
  ring

theorem old_firstPoint_excess_nonneg (k : ℕ) (i : Coord k) :
    0 ≤ inner ℝ (pad k (vertices k i)) (firstPoint k)-‖firstPoint k‖^2 := by
  rw [old_inner_firstPoint,firstPoint_norm_sq]
  have ht := (Reset.firstT_bounds (h := height (k+1)) (a_pos k) (a_le_one k)
    (parameter_slack k).2.2.2.2).2
  have h := mul_le_mul_of_nonneg_left (vertex_inner_optimum k i)
    (show 0≤1-Reset.firstT (a k) (height (k+1)) (oscillation (k+1))/2 by linarith)
  nlinarith only [h]

theorem p_firstPoint_excess (k : ℕ) :
    inner ℝ (p (Fin.last k)) (firstPoint k)-‖firstPoint k‖^2=0 := by
  have hpo : inner ℝ (p (Fin.last k)) (pad k (optimum k))=a k/2 := by
    rw [real_inner_comm,pad_inner_new_p,real_inner_self_eq_norm_sq,optimum_norm_sq]
  rw [firstPoint_norm_sq]
  simp only [firstPoint,inner_add_right,inner_smul_right,hpo,new_p_inner_self]
  linear_combination Reset.firstT_equation (h := height (k+1)) (M := oscillation (k+1)) (a_pos k)

theorem r_firstPoint_excess (k : ℕ) :
    inner ℝ (r (Fin.last k)) (firstPoint k)-‖firstPoint k‖^2=
      Reset.firstT (a k) (height (k+1)) (oscillation (k+1))*
        (2*(oscillation (k+1))^2-3*(height (k+1))^2) := by
  have hro : inner ℝ (r (Fin.last k)) (pad k (optimum k))=0 := by
    rw [real_inner_comm,pad_inner_new_r]
  rw [firstPoint_norm_objective]
  simp only [firstPoint,inner_add_right,inner_smul_right,hro,new_r_inner_p,mul_zero,zero_add]
  exact Reset.first_r_excess (a_pos k)

theorem s_firstPoint_excess (k : ℕ) :
    inner ℝ (s (Fin.last k)) (firstPoint k)-‖firstPoint k‖^2=
      -Reset.firstT (a k) (height (k+1)) (oscillation (k+1))*
        (6*(oscillation (k+1))^2+3*(height (k+1))^2) := by
  have hso : inner ℝ (s (Fin.last k)) (pad k (optimum k))=0 := by
    rw [real_inner_comm,pad_inner_new_s]
  have hsp : inner ℝ (s (Fin.last k)) (p (Fin.last k))=
      (height (k+1))^2-4*(oscillation (k+1))^2 := by
    rw [real_inner_comm]
    exact new_p_inner_s k
  rw [firstPoint_norm_objective]
  simp only [firstPoint,inner_add_right,inner_smul_right,hso,hsp,mul_zero,zero_add]
  exact Reset.first_s_excess (a_pos k)

theorem firstPoint_excess_signs (k : ℕ) :
    0 < inner ℝ (r (Fin.last k)) (firstPoint k)-‖firstPoint k‖^2 ∧
      inner ℝ (s (Fin.last k)) (firstPoint k)-‖firstPoint k‖^2<0 := by
  rw [r_firstPoint_excess,s_firstPoint_excess]
  obtain ⟨ha,ha1,hh,h63,hM⟩ := parameter_slack k
  have hh' : (height (k+1))^2<a k/16 := by
    have h := (div_lt_iff₀ ha).mp (hh.trans h63)
    linarith
  exact Reset.first_excess_signs ha ha1 hh' hM

/-- Every full-input vertex other than the new s has nonnegative excess. -/
theorem firstPoint_other_excess_nonneg (k : ℕ) (i : Coord (k+1)) (hi : i≠newSIndex k) :
    0 ≤ inner ℝ (vertices (k+1) i) (firstPoint k)-‖firstPoint k‖^2 := by
  rcases coord_old_or_new k i with ⟨j,rfl⟩ | rfl | rfl | he
  · rw [← pad_vertices]
    exact old_firstPoint_excess_nonneg k j
  · exact (p_firstPoint_excess k).ge
  · exact (firstPoint_excess_signs k).1.le
  · exact (hi he).elim

/-- The unique entering choice under the actual weighted NNLS gradient
rule, compared against every vertex of the full printed input. -/
theorem firstPoint_unique_nnls_entering (k : ℕ) :
    nnlsPrice (k+1) (firstPoint k) (newSIndex k)<0 ∧
      ∀ i : Coord (k+1),i≠newSIndex k →
        nnlsPrice (k+1) (firstPoint k) (newSIndex k)<nnlsPrice (k+1) (firstPoint k) i := by
  have hs := nnlsPrice_neg (k+1) (firstPoint k) (newSIndex k) (firstPoint_excess_signs k).2
  refine ⟨hs,?_⟩
  intro i hi
  exact hs.trans_le (nnlsPrice_nonneg _ _ _ (firstPoint_other_excess_nonneg k i hi))

end
end SPLP.Simplex
