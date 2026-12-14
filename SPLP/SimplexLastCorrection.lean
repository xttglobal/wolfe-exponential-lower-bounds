/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexLastGeometry

namespace SPLP.Simplex
noncomputable section

theorem last_projection_zero_iff (i : Fin 3) : lastProjectionWeights i=0 ↔ i=0 := by
  fin_cases i <;> norm_num [lastProjectionWeights]

theorem last_full_step (w : Fin 3 → ℝ) : MaximalFeasibleStep Finset.univ w lastProjectionWeights 1 := by
  refine ⟨by norm_num,le_rfl,?_,fun _ _ hle _ => hle⟩
  intro i _
  simpa [mixWeights] using lastProjectionWeights_nonneg i

theorem last_delete_p : (Finset.univ : Finset (Fin 3))\{0}=lastPair := by
  ext i
  fin_cases i <;> simp [lastPair]

theorem last_pair_projection (k : ℕ) : AffineProjectionOn (lastFamily k) lastPair lastProjectionWeights :=
  affineProjectionOn_of_stationarity _ _ _ lastProjectionWeights_pair_sum ((height (k+1))^2)
    (fun i _ => by rw [lastProjectionWeights_pair_point];exact lastFamily_stationarity k i)

theorem last_pair_correction (k : ℕ) {B : Finset (Fin 3)} {w z : Fin 3 → ℝ} {n : ℕ}
    (run : MinorCorrection (lastFamily k) lastPair w B z n) :
    B=lastPair ∧ n=1 ∧ ∀ i∈lastPair,z i=lastProjectionWeights i := by
  obtain ⟨ι,hι,p,u,hr,_,_,_,_,_,_,huniq⟩ := last_pair_corral k
  apply minorCorrection_forced_accept (lastFamily_affineIndependent k)
    lastProjectionWeights_pair_sum lastProjectionWeights_pair_pos _ run
  simpa only [lastProjectionWeights_pair_point] using huniq

/-- Every last correction takes the full ratio step, removes only p, and
accepts the r/s pair on its second projection. -/
theorem last_correction_unique (k : ℕ) {B : Finset (Fin 3)} {w z : Fin 3 → ℝ} {n : ℕ}
    (run : MinorCorrection (lastFamily k) Finset.univ w B z n) :
    B=lastPair ∧ n=2 ∧ (∀ i∈lastPair,z i=lastProjectionWeights i) ∧
      weightedPoint (lastFamily k) B z=lastPoint k := by
  cases run with
  | accept hz hpos =>
    have he := last_projection_unique k hz
    have hp := hpos 0 (Finset.mem_univ _)
    rw [he] at hp
    norm_num [lastProjectionWeights] at hp
  | @delete A w z θ D B u n hz hbad hstep hD next =>
    have he := last_projection_unique k hz
    subst z
    have hθ := hstep.unique (last_full_step w) (fun _ _ => rfl)
    subst θ
    have hm : mixWeights w lastProjectionWeights 1=lastProjectionWeights := by
      funext i
      simp [mixWeights]
    rw [hm] at hD next
    have hD' := hD.unique_zero (fun i _ => last_projection_zero_iff i)
    subst D
    rw [last_delete_p] at next
    obtain ⟨hB,hn,hw⟩ := last_pair_correction k next
    refine ⟨hB,by omega,hw,?_⟩
    rw [hB,← lastProjectionWeights_pair_point]
    exact Finset.sum_congr rfl (fun i hi => by rw [hw i hi])

/-- A concrete last-transition execution, valid under both zero-deletion
conventions since p is the only projected zero coefficient. -/
theorem last_correction_exists (k : ℕ) :
    MinorCorrection (lastFamily k) Finset.univ (lastWarmWeights k) lastPair lastProjectionWeights 2 := by
  have hD : AllowedDeletion Finset.univ (mixWeights (lastWarmWeights k) lastProjectionWeights 1) {0} := by
    refine ⟨by simp,?_,Or.inl (by simp)⟩
    intro i hi
    have hi0 : i=0 := Finset.mem_singleton.mp hi
    subst i
    simp [mixWeights,lastProjectionWeights]
  have hnext : MinorCorrection (lastFamily k) (Finset.univ\{0})
      (mixWeights (lastWarmWeights k) lastProjectionWeights 1) lastPair lastProjectionWeights 1 := by
    rw [last_delete_p]
    exact .accept (last_pair_projection k) lastProjectionWeights_pair_pos
  exact .delete (last_projection_data k).1
    ⟨0,Finset.mem_univ _,by norm_num [lastProjectionWeights]⟩
    (last_full_step (lastWarmWeights k)) hD hnext

end
end SPLP.Simplex
