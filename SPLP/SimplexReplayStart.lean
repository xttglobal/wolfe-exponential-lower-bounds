/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayPaths

namespace SPLP.Simplex
noncomputable section

theorem eta_lt_one {j : ℕ} (hj : 0<j) : eta j<1 := by
  have hn : 0<100*j^4 := by positivity
  have hp : (1:ℝ)<2^(100*j^4) := one_lt_pow₀ (by norm_num) hn.ne'
  exact (inv_lt_one₀ (by positivity)).mpr hp

theorem nnlsWeight_nonbase_lt_one (k : ℕ) (i : Coord k) (hi : i≠none) : nnlsWeight k i<1 := by
  rcases i with _ | ⟨j,t⟩
  · exact (hi rfl).elim
  · have he := eta_lt_one (j := j.val+1) (by omega)
    have hp := eta_pos (j.val+1)
    dsimp only [nnlsWeight]
    split_ifs
    · exact he
    · nlinarith

theorem lastPoint_old_nnlsPrice (k : ℕ) (i : Coord k) :
    nnlsPrice (k+1) (lastPoint k) (padIndex k i)=
      -nnlsWeight k i*((height (k+1))^2/(1+(height (k+1))^2)) := by
  rw [nnlsPrice_eq,nnlsWeight_pad,← pad_vertices,pad_inner_lastPoint,lastPoint_norm_sq]
  ring

theorem lastPoint_new_nnlsPrice (k : ℕ) (i : Fin 3) :
    nnlsPrice (k+1) (lastPoint k) (some (Fin.last k,i))=0 := by
  rw [nnlsPrice_eq]
  change nnlsWeight (k+1) _/(1+‖lastPoint k‖^2)*
    (inner ℝ (lastFamily k i) (lastPoint k)-‖lastPoint k‖^2)=0
  rw [lastFamily_stationarity,lastPoint_norm_sq,sub_self,mul_zero]

/-- The pair alone uniquely selects the old base vertex, including when
there are no other old levels. This starts the replay without an assumed
positive old block mass. -/
theorem replay_initial_unique_entering (k : ℕ) :
    nnlsPrice (k+1) (lastPoint k) none<0 ∧
    ∀ i : Coord (k+1),i≠none →
      nnlsPrice (k+1) (lastPoint k) none<nnlsPrice (k+1) (lastPoint k) i := by
  have hc : 0<(height (k+1))^2/(1+(height (k+1))^2) :=
    div_pos (sq_pos_of_pos (height_pos _)) (by positivity)
  have hb : nnlsPrice (k+1) (lastPoint k) none= -((height (k+1))^2/(1+(height (k+1))^2)) := by
    have h := lastPoint_old_nnlsPrice k none
    simpa only [padIndex,nnlsWeight_base,neg_one_mul] using h
  refine ⟨by rw [hb];linarith,?_⟩
  intro i hi
  rw [hb]
  rcases coord_old_or_new k i with ⟨j,rfl⟩ | rfl | rfl | rfl
  · rw [lastPoint_old_nnlsPrice]
    have hj : j≠none := by intro he;exact hi (he ▸ rfl)
    have hw := nnlsWeight_nonbase_lt_one k j hj
    nlinarith [mul_pos (sub_pos.mpr hw) hc]
  · rw [newPIndex,lastPoint_new_nnlsPrice]
    linarith
  · rw [newRIndex,lastPoint_new_nnlsPrice]
    linarith
  · rw [newSIndex,lastPoint_new_nnlsPrice]
    linarith

def replayInitialWeights (k : ℕ) : Coord k → ℝ := fun i => if i=none then 1 else 0

def replayInitialSupport (k : ℕ) : Finset (Option (Option (Coord k))) := PairExtension.support {none}

theorem replayInitialWeights_sum (k : ℕ) : ∑ i∈({none} : Finset (Coord k)),replayInitialWeights k i=1 := by
  simp [replayInitialWeights]

theorem replayInitialWeights_point (k : ℕ) :
    weightedPoint (vertices k) {none} (replayInitialWeights k)=base k := by
  simp [weightedPoint,replayInitialWeights]

theorem replayInitialWeights_projection (k : ℕ) :
    AffineProjectionOn (vertices k) {none} (replayInitialWeights k) := by
  apply affineProjectionOn_of_stationarity _ _ _ (replayInitialWeights_sum k) (‖base k‖^2)
  intro i hi
  have he : i=none := Finset.mem_singleton.mp hi
  subst i
  rw [replayInitialWeights_point,vertices_none,real_inner_self_eq_norm_sq]

def replayInitialProjection (k : ℕ) : Option (Option (Coord k)) → ℝ :=
  PairExtension.weights (replayScale k (base k)) (replayInitialWeights k)

theorem replay_initial_projection (k : ℕ) :
    AffineProjectionOn (replayFamily k) (replayInitialSupport k) (replayInitialProjection k) := by
  have h := replay_projection k {none} (replayInitialWeights k) (replayInitialWeights_projection k)
  rwa [replayInitialWeights_point] at h

theorem replay_initial_projection_pos (k : ℕ) : ∀ i∈replayInitialSupport k,0<replayInitialProjection k i := by
  have hz := affine_weights_norm_pos k {none} (replayInitialWeights k) (replayInitialWeights_sum k)
  rw [replayInitialWeights_point] at hz
  apply (PairExtension.positive_iff {none} (replayInitialWeights k) (replayScale_bounds k hz)).mpr
  intro i hi
  have he : i=none := Finset.mem_singleton.mp hi
  subst i
  simp [replayInitialWeights]

/-- Every correction after adjoining the old base to the pair accepts its
first projection with all three coefficients strictly positive. -/
theorem replay_initial_correction_unique (k : ℕ)
    {B : Finset (Option (Option (Coord k)))} {w z : Option (Option (Coord k)) → ℝ} {n : ℕ}
    (run : MinorCorrection (replayFamily k) (replayInitialSupport k) w B z n) :
    B=replayInitialSupport k ∧ n=1 ∧ ∀ i∈replayInitialSupport k,z i=replayInitialProjection k i :=
  minorCorrection_forced_accept (replayFamily_affineIndependent k) (replay_initial_projection k).1
    (replay_initial_projection_pos k) ((replay_initial_projection k).unique_point _) run

theorem replay_initial_correction_exists (k : ℕ) :
    MinorCorrection (replayFamily k) (replayInitialSupport k)
      (PairExtension.weights 0 (replayInitialWeights k)) (replayInitialSupport k) (replayInitialProjection k) 1 :=
  .accept (replay_initial_projection k) (replay_initial_projection_pos k)

end
end SPLP.Simplex
