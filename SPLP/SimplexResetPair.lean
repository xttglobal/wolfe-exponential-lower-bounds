/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetDeletion

namespace SPLP.Simplex
noncomputable section

def resetPairWeights (k : ℕ) : Option (Option (TerminalIndex k)) → ℝ
  | none => 1-Reset.theta (a k) (height (k+1)) (oscillation (k+1))
  | some none => Reset.theta (a k) (height (k+1)) (oscillation (k+1))
  | some (some _) => 0

theorem resetPairWeights_sum (k : ℕ) : ∑ i∈resetPair k,resetPairWeights k i=1 := by
  simp [resetPair,resetPairWeights]

theorem resetPairWeights_pos (k : ℕ) : ∀ i∈resetPair k,0<resetPairWeights k i := by
  have ht := Reset.theta_bounds (h := height (k+1)) (a_pos k) (parameter_slack k).2.2.2.2
  intro i hi
  simp only [resetPair,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact sub_pos.mpr ht.2
  · exact ht.1

theorem resetPairWeights_point (k : ℕ) : weightedPoint (resetFamily k) (resetPair k) (resetPairWeights k)=
    (1-Reset.theta (a k) (height (k+1)) (oscillation (k+1))) • s (Fin.last k)+
      Reset.theta (a k) (height (k+1)) (oscillation (k+1)) • p (Fin.last k) := by
  simp [weightedPoint,resetPair,resetPairWeights,resetFamily,Reset.resetVertices]

theorem resetPairWeights_stationarity (k : ℕ) : ∀ i∈resetPair k,
    inner ℝ (resetFamily k i) (weightedPoint (resetFamily k) (resetPair k) (resetPairWeights k))=
      inner ℝ (s (Fin.last k)) (weightedPoint (resetFamily k) (resetPair k) (resetPairWeights k)) := by
  intro i hi
  simp only [resetPair,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · rfl
  · change inner ℝ (p (Fin.last k)) _=inner ℝ (s (Fin.last k)) _
    rw [resetPairWeights_point]
    have hsp : inner ℝ (s (Fin.last k)) (p (Fin.last k))=
        (height (k+1))^2-4*(oscillation (k+1))^2 := by
      rw [real_inner_comm]
      exact new_p_inner_s k
    simp only [inner_add_right,inner_smul_right,new_p_inner_self,new_p_inner_s,new_s_inner_self,hsp]
    have ht := Reset.theta_equation (h := height (k+1)) (M := oscillation (k+1)) (a_pos k)
    dsimp only [Reset.E,Reset.L] at ht
    linear_combination ht

theorem reset_pair_projection_certificate (k : ℕ) :
    AffineProjectionOn (resetFamily k) (resetPair k) (resetPairWeights k) :=
  affineProjectionOn_of_stationarity _ _ _ (resetPairWeights_sum k) _ (resetPairWeights_stationarity k)

theorem reset_pair_corral (k : ℕ) : IsCorralAt
    (maintainedSet (resetFamily k) (resetPair k))
    (weightedPoint (resetFamily k) (resetPair k) (resetPairWeights k)) :=
  corral_on_of_positive_stationarity _ (resetFamily_linearIndependent k).affineIndependent _ _
    (resetPairWeights_sum k) (resetPairWeights_pos k) _ (resetPairWeights_stationarity k)

/-- Completed reset output is the exact p/s corral with the printed theta,
for every legal correction execution. -/
theorem reset_completed_output (k : ℕ) {B : Finset (Option (Option (TerminalIndex k)))}
    {w : Option (Option (TerminalIndex k)) → ℝ} {n : ℕ}
    (run : MinorCorrection (resetFamily k) Finset.univ (resetWarmWeights k) B w n) :
    B=resetPair k ∧ (∀ i∈B,w i=resetPairWeights k i) ∧
      weightedPoint (resetFamily k) B w=
        weightedPoint (resetFamily k) (resetPair k) (resetPairWeights k) ∧
      IsCorralAt (maintainedSet (resetFamily k) B) (weightedPoint (resetFamily k) B w) := by
  have hB := reset_deletes_all_old k run
  subst B
  have he := reset_pair_projection k run.output_projection.1
  have hw : ∀ i∈resetPair k,w i=resetPairWeights k i := by
    intro i hi
    simp only [resetPair,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact he.2
    · exact he.1
  have hp : weightedPoint (resetFamily k) (resetPair k) w=
      weightedPoint (resetFamily k) (resetPair k) (resetPairWeights k) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hw i hi]
  exact ⟨rfl,hw,hp,hp.symm ▸ reset_pair_corral k⟩

end
end SPLP.Simplex
