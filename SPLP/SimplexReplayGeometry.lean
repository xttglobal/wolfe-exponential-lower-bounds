/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexLastNNLS
import SPLP.PairExtension

namespace SPLP.Simplex
noncomputable section

/-- The literal old family with the new r and s pair adjoined. -/
def replayFamily (k : ℕ) : Option (Option (Coord k)) → Space (k+1)
  | none => s (Fin.last k)
  | some none => r (Fin.last k)
  | some (some i) => pad k (vertices k i)

def replayScale (k : ℕ) (z : Space k) : ℝ :=
  (height (k+1))^2/(‖z‖^2+(height (k+1))^2)

def replayPoint (k : ℕ) (z : Space k) : Space (k+1) :=
  replayScale k z • pad k z+(1-replayScale k z) • lastPoint k

theorem affine_weights_norm_pos (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hs : ∑ i∈A,w i=1) : 0<‖weightedPoint (vertices k) A w‖^2 := by
  have hne : weightedPoint (vertices k) A w≠0 := by
    intro he
    have hw := (linearIndependent_iff'.mp (vertices_linearIndependent k)) A w he
    have hz : ∑ i∈A,w i=0 := Finset.sum_eq_zero hw
    linarith
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

theorem replayScale_bounds (k : ℕ) {z : Space k} (hz : 0<‖z‖^2) :
    replayScale k z∈Set.Ioo 0 1 := by
  have hh : 0<(height (k+1))^2 := sq_pos_of_pos (height_pos _)
  have hd : 0<‖z‖^2+(height (k+1))^2 := by positivity
  exact ⟨div_pos hh hd,(div_lt_one hd).mpr (by linarith)⟩

theorem replayScale_balance (k : ℕ) (z : Space k) :
    replayScale k z*‖z‖^2=(1-replayScale k z)*(height (k+1))^2 := by
  have hd : ‖z‖^2+(height (k+1))^2≠0 := by
    have hh : 0<(height (k+1))^2 := sq_pos_of_pos (height_pos _)
    positivity
  unfold replayScale
  field_simp
  ring

theorem pad_inner_lastPoint (k : ℕ) (z : Space k) : inner ℝ (pad k z) (lastPoint k)=0 :=
  pad_inner_last k z 0 (height (k+1))

theorem replay_old_inner (k : ℕ) (v z : Space k) :
    inner ℝ (pad k v) (replayPoint k z)=replayScale k z*inner ℝ v z := by
  simp only [replayPoint,inner_add_right,inner_smul_right,pad_inner,pad_inner_lastPoint,mul_zero,add_zero]

theorem replay_pair_inner (k : ℕ) (z : Space k) (b : Bool) :
    inner ℝ (terminalVertex (k+1) (some (Fin.last k,b))) (replayPoint k z)=
      (1-replayScale k z)*(height (k+1))^2 := by
  have hr : inner ℝ (r (Fin.last k)) (pad k z)=0 := by rw [real_inner_comm];exact pad_inner_new_r k z
  have hs : inner ℝ (s (Fin.last k)) (pad k z)=0 := by rw [real_inner_comm];exact pad_inner_new_s k z
  cases b
  · change inner ℝ (r (Fin.last k)) (replayPoint k z)=_
    simp only [replayPoint,inner_add_right,inner_smul_right,hr,mul_zero,zero_add]
    exact congrArg ((1-replayScale k z)*·) (lastFamily_stationarity k 1)
  · change inner ℝ (s (Fin.last k)) (replayPoint k z)=_
    simp only [replayPoint,inner_add_right,inner_smul_right,hs,mul_zero,zero_add]
    exact congrArg ((1-replayScale k z)*·) (lastFamily_stationarity k 2)

theorem replayPoint_norm_sq (k : ℕ) (z : Space k) :
    ‖replayPoint k z‖^2=replayScale k z*‖z‖^2 := by
  have hp : ‖pad k z‖=‖z‖ := (padIsometry k).norm_map z
  rw [replayPoint,norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hp,lastPoint_norm_sq,
    real_inner_smul_left,inner_smul_right,pad_inner_lastPoint,mul_zero,add_zero]
  have hb := replayScale_balance k z
  linear_combination -(1-replayScale k z)*hb

theorem replayPoint_norm_formula (k : ℕ) (z : Space k) :
    ‖replayPoint k z‖^2=(height (k+1))^2*‖z‖^2/(‖z‖^2+(height (k+1))^2) := by
  rw [replayPoint_norm_sq,replayScale]
  ring

theorem replay_weights_point (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ) (ρ : ℝ) :
    weightedPoint (replayFamily k) (PairExtension.support A) (PairExtension.weights ρ w)=
      ρ • pad k (weightedPoint (vertices k) A w)+(1-ρ) • lastPoint k := by
  rw [weightedPoint,PairExtension.sum_support]
  simp only [PairExtension.weights,replayFamily]
  have hp : (∑ i∈A,(ρ*w i) • pad k (vertices k i))=
      ρ • pad k (weightedPoint (vertices k) A w) := by
    simp only [weightedPoint,show pad k=padLinear k from rfl,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [hp,lastPoint_midpoint]
  module

theorem replay_projection (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hw : AffineProjectionOn (vertices k) A w) :
    AffineProjectionOn (replayFamily k) (PairExtension.support A)
      (PairExtension.weights (replayScale k (weightedPoint (vertices k) A w)) w) := by
  let z := weightedPoint (vertices k) A w
  have hn := affine_minimum_inner (affineSpan ℝ (maintainedSet (vertices k) A))
    (weightedPoint_mem_affineSpan hw.1) hw.2
  have hp : weightedPoint (replayFamily k) (PairExtension.support A)
      (PairExtension.weights (replayScale k z) w)=replayPoint k z := replay_weights_point k A w _
  apply affineProjectionOn_of_stationarity _ _ _ (PairExtension.weights_sum A w hw.1 _)
    (replayScale k z*‖z‖^2)
  intro i hi
  rw [hp]
  rcases i with _ | (_ | i)
  · exact (replay_pair_inner k z true).trans (replayScale_balance k z).symm
  · exact (replay_pair_inner k z false).trans (replayScale_balance k z).symm
  · change inner ℝ (pad k (vertices k i)) (replayPoint k z)=_
    rw [replay_old_inner]
    apply congrArg (replayScale k z*·)
    exact hn _ (subset_affineSpan ℝ _ ⟨i,(PairExtension.old_mem A i).mp hi,rfl⟩)

theorem replay_old_excess (k : ℕ) (v z : Space k) :
    inner ℝ (pad k v) (replayPoint k z)-‖replayPoint k z‖^2=
      replayScale k z*(inner ℝ v z-‖z‖^2) := by
  rw [replay_old_inner,replayPoint_norm_sq]
  ring

theorem replay_p_excess (k : ℕ) (z : Space k) :
    inner ℝ (p (Fin.last k)) (replayPoint k z)-‖replayPoint k z‖^2=
      replayScale k z*inner ℝ z (optimum k)/2 := by
  have hp : inner ℝ (p (Fin.last k)) (pad k z)=inner ℝ z (optimum k)/2 := by
    rw [real_inner_comm];exact pad_inner_new_p k z
  have hh := lastFamily_stationarity k 0
  change inner ℝ (p (Fin.last k)) (lastPoint k)=(height (k+1))^2 at hh
  rw [replayPoint_norm_sq]
  simp only [replayPoint,inner_add_right,inner_smul_right,hp,hh]
  have hb := replayScale_balance k z
  linarith

end
end SPLP.Simplex
