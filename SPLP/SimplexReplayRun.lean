/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayInitialMajor
import SPLP.SimplexReplayTerminal
import SPLP.NNLSRunTrace
import SPLP.SimplexNNLSBaseRun

namespace SPLP.Simplex
noncomputable section

/-- Every complete actual old run, including its initialization, repeats
from any actual completed pair state. All major and minor supports are
recorded, and the new execution satisfies the full-input stopping test. -/
theorem replay_complete_run (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N)
    (W : Coord (k+1) → ℝ)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W) :
    ∃ V : Coord (k+1) → ℝ,
      NNLSTrace (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W
        (replayFullSupport k (run.support N)) V
        ((nnlsSlice run.support 1 N).map (replayFullSupport k))
        ((nnlsSlice run.minorPath 0 N).map (List.map (replayFullSupport k))) ∧
      ∀ i,0≤nnlsGradient (nnlsColumns (k+1)) Lift.target (replayFullSupport k (run.support N)) V i := by
  have hN := nnls_run_length_pos k run
  have hfirst := nnls_run_first_update k run
  have hsum : 1+(N-1)=N := by omega
  have htail : NNLSTrace (nnlsColumns k) Lift.target {none} (run.weights 1)
      (run.support N) (run.weights N) (nnlsSlice run.support 2 (N-1))
      (nnlsSlice run.minorPath 1 (N-1)) := by
    simpa only [hsum,hfirst.1] using run.trace_between 1 (N-1) (by omega)
  have hpos : ∀ i∈({none} : Finset (Coord k)),0<replayInitialWeights k i := by
    intro i hi
    have he : i=none := Finset.mem_singleton.mp hi
    subst i
    simp [replayInitialWeights]
  have hcoef : ∀ i∈({none} : Finset (Coord k)),run.weights 1 i=
      canonicalNNLSWeights (vertices k) (nnlsWeight k) {none} (replayInitialWeights k) i := by
    intro i hi
    have he : i=none := Finset.mem_singleton.mp hi
    subst i
    rw [hfirst.2.2.1]
    simp [canonicalNNLSWeights,replayInitialWeights_point,Diagonal.weights,Projective.weights,
      nnlsWeight_base,replayInitialWeights]
  obtain ⟨u,V,hu,hupos,hU,hnew,hV⟩ := replay_trace k htail (replayInitialWeights k)
    (replayInitialWeights_projection k) hpos hcoef
    (replayFullWarm k {none} (replayInitialWeights k)) (fun _ _ => rfl)
  refine ⟨V,?_,(replay_terminal_iff k (run.support N) u hu.1
    (fun i hi => (hupos i hi).le) (run.weights N) hU V hV).mp run.terminal⟩
  rw [nnlsSlice_cons run.support 1 N hN,nnlsSlice_cons run.minorPath 0 N hN,
    List.map_cons,List.map_cons,hfirst.1,hfirst.2.1,List.map_cons,List.map_nil]
  exact .step (replay_pair_major_exists k W hW) hnew

/-- Conversely every actual terminal replay from the pair is an old
execution from zero, including all completed supports and every minor path.
This excludes extraneous replay trajectories rather than merely producing
one intended trajectory. -/
theorem replay_complete_trace_pullback (k : ℕ)
    {X C : Finset (Coord (k+1))} {W Z : Coord (k+1) → ℝ}
    {supports : List (Finset (Coord (k+1)))} {paths : List (List (Finset (Coord (k+1))))}
    (run : NNLSTrace (nnlsColumns (k+1)) Lift.target X W C Z supports paths)
    (hX : X=replayFullSupport k ∅)
    (hW : LeastSquaresProjectionOn (nnlsColumns (k+1)) Lift.target (replayFullSupport k ∅) W)
    (stop : ∀ i,0≤nnlsGradient (nnlsColumns (k+1)) Lift.target C Z i) :
    ∃ (B : Finset (Coord k)) (U : Coord k → ℝ)
      (oldSupports : List (Finset (Coord k))) (oldPaths : List (List (Finset (Coord k)))),
      C=replayFullSupport k B ∧ supports=oldSupports.map (replayFullSupport k) ∧
      paths=oldPaths.map (List.map (replayFullSupport k)) ∧
      NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B U oldSupports oldPaths ∧
      ∀ i,0≤nnlsGradient (nnlsColumns k) Lift.target B U i := by
  cases run with
  | nil =>
    have hn := stop none
    rw [hX,replay_pair_nnls_gradient k W hW] at hn
    exact (not_lt_of_ge hn (replay_initial_unique_entering k).1).elim
  | @step X W Y T C Z path supports paths major tail =>
    have hmajor := major
    rw [hX] at hmajor
    obtain ⟨hY,hpath,hT⟩ := replay_pair_major_unique k W hW hmajor
    have hpos : ∀ i∈({none} : Finset (Coord k)),0<replayInitialWeights k i := by
      intro i hi
      have he : i=none := Finset.mem_singleton.mp hi
      subst i
      simp [replayInitialWeights]
    have hbase : ∀ i∈({none} : Finset (Coord k)),nnlsBaseWeights k i=
        canonicalNNLSWeights (vertices k) (nnlsWeight k) {none} (replayInitialWeights k) i := by
      intro i _
      simp only [nnlsBaseWeights,canonicalNNLSWeights,replayInitialWeights_point]
    obtain ⟨B,u,U,oldSupports,oldPaths,hC,hs,hps,hu,hupos,hU,hold,hZ⟩ :=
      replay_trace_pullback k tail {none} (replayInitialWeights k) hY
        (replayInitialWeights_projection k) hpos hT (nnlsBaseWeights k) hbase
    refine ⟨B,U,{none}::oldSupports,[{none}]::oldPaths,hC,?_,?_,
      .step (nnls_initial_step_exists k) hold,?_⟩
    · simp only [List.map_cons,hY,hs]
    · simp only [List.map_cons,List.map_nil,hpath,hps]
    · apply (replay_terminal_iff k B u hu.1 (fun i hi => (hupos i hi).le) U hU Z hZ).mpr
      rwa [hC] at stop

end
end SPLP.Simplex
