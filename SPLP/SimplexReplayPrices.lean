/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayGeometry

namespace SPLP.Simplex
noncomputable section

theorem convex_inner_optimum_pos (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) (hw : ∀ i∈A,0≤w i) :
    0 < inner ℝ (weightedPoint (vertices k) A w) (optimum k) := by
  have hh : ∑ i∈A,w i*a k≤∑ i∈A,w i*inner ℝ (vertices k i) (optimum k) := by
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (vertex_inner_optimum k i) (hw i hi))
  rw [← Finset.sum_mul,hs,one_mul] at hh
  rw [weightedPoint,sum_inner]
  simp only [real_inner_smul_left]
  exact (a_pos k).trans_le hh

theorem replay_p_excess_pos (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) (hw : ∀ i∈A,0≤w i) :
    0 < inner ℝ (p (Fin.last k)) (replayPoint k (weightedPoint (vertices k) A w))-
      ‖replayPoint k (weightedPoint (vertices k) A w)‖^2 := by
  rw [replay_p_excess]
  exact div_pos (mul_pos (replayScale_bounds k (affine_weights_norm_pos k A w hs)).1
    (convex_inner_optimum_pos k A w hs hw)) (by norm_num)

theorem replay_pair_excess_zero (k : ℕ) (z : Space k) (b : Bool) :
    inner ℝ (terminalVertex (k+1) (some (Fin.last k,b))) (replayPoint k z)-‖replayPoint k z‖^2=0 := by
  rw [replay_pair_inner,replayPoint_norm_sq,← replayScale_balance,sub_self]

def replayPriceFactor (k : ℕ) (z : Space k) : ℝ :=
  replayScale k z*(1+‖z‖^2)/(1+‖replayPoint k z‖^2)

theorem replayPriceFactor_pos (k : ℕ) {z : Space k} (hz : 0<‖z‖^2) :
    0<replayPriceFactor k z := by
  unfold replayPriceFactor
  exact div_pos (mul_pos (replayScale_bounds k hz).1 (by positivity)) (by positivity)

/-- Every old weighted gradient is multiplied by the same positive factor;
the literal old diagonal weights are unchanged by padding. -/
theorem replay_nnlsPrice_old (k : ℕ) (z : Space k) (i : Coord k) :
    nnlsPrice (k+1) (replayPoint k z) (padIndex k i)=replayPriceFactor k z*nnlsPrice k z i := by
  rw [nnlsPrice_eq,nnlsPrice_eq,nnlsWeight_pad,← pad_vertices,replay_old_excess]
  have hd : (1+‖z‖^2 : ℝ)≠0 := by positivity
  have hd' : (1+‖replayPoint k z‖^2 : ℝ)≠0 := by positivity
  unfold replayPriceFactor
  field_simp

/-- A negative uniquely entering old vertex remains uniquely entering in
the full next-level input; p and the retained pair cannot interfere. -/
theorem replay_unique_entering (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) (hw : ∀ i∈A,0≤w i) (i : Coord k)
    (hneg : nnlsPrice k (weightedPoint (vertices k) A w) i<0)
    (hunique : ∀ j : Coord k,j≠i →
      nnlsPrice k (weightedPoint (vertices k) A w) i<nnlsPrice k (weightedPoint (vertices k) A w) j) :
    nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A w)) (padIndex k i)<0 ∧
    ∀ j : Coord (k+1),j≠padIndex k i →
      nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A w)) (padIndex k i)<
        nnlsPrice (k+1) (replayPoint k (weightedPoint (vertices k) A w)) j := by
  let z := weightedPoint (vertices k) A w
  have hf := replayPriceFactor_pos k (affine_weights_norm_pos k A w hs)
  have hn : nnlsPrice (k+1) (replayPoint k z) (padIndex k i)<0 := by
    rw [replay_nnlsPrice_old]
    exact mul_neg_of_pos_of_neg hf hneg
  refine ⟨hn,?_⟩
  intro j hj
  rcases coord_old_or_new k j with ⟨l,rfl⟩ | rfl | rfl | rfl
  · rw [replay_nnlsPrice_old,replay_nnlsPrice_old]
    exact mul_lt_mul_of_pos_left (hunique l (fun he => hj (congrArg (padIndex k) he))) hf
  · apply hn.trans_le
    apply nnlsPrice_nonneg
    exact (replay_p_excess_pos k A w hs hw).le
  · apply hn.trans_le
    apply nnlsPrice_nonneg
    exact (replay_pair_excess_zero k z false).ge
  · apply hn.trans_le
    apply nnlsPrice_nonneg
    exact (replay_pair_excess_zero k z true).ge

end
end SPLP.Simplex
