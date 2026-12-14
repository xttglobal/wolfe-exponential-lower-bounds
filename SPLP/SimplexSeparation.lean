/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPrefixTrace
import SPLP.NNLSRunTrace
import SPLP.SimplexNNLSBaseRun

namespace SPLP.Simplex
noncomputable section

theorem prefixFullSupport_base (k : ℕ) : prefixFullSupport k {none}={none} := by
  simp [prefixFullSupport,padIndex]

theorem prefix_base_coefficients (k : ℕ) (W : Coord (k+1) → ℝ)
    (hW : W none=Lift.scale (base (k+1))) :
    ∀ i∈prefixFullSupport k {none},W i=prefixFullWarm k {none} (replayInitialWeights k) i := by
  intro i hi
  rw [prefixFullSupport_base] at hi
  have hi' : i=none := Finset.mem_singleton.mp hi
  subst i
  have he : prefixFullWarm k {none} (replayInitialWeights k) none=Lift.scale (base k) := by
    change Embedding.weights (padIndex k)
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) {none} (replayInitialWeights k)) (padIndex k none)=_
    rw [Embedding.weights_apply _ (padIndex_injective k)]
    simp [canonicalNNLSWeights,replayInitialWeights_point,Diagonal.weights,Projective.weights,
      nnlsWeight_base,replayInitialWeights]
  rw [he,hW,← pad_base,Lift.scale,padded_norm]
  rfl

/-- Every actual old complete run is an initial execution of the next
level, from the actual zero start, with all its minor corrections intact.
This is the existence direction of the printed level-separation lemma. -/
theorem separated_old_run_prefix (k : ℕ) {N : ℕ} (run : NNLSRun (nnlsColumns k) Lift.target N) :
    ∃ V : Coord (k+1) → ℝ,
      NNLSTrace (nnlsColumns (k+1)) Lift.target ∅ 0 (prefixFullSupport k (run.support N)) V
        ((nnlsSlice run.support 1 N).map (prefixFullSupport k))
        ((nnlsSlice run.minorPath 0 N).map (List.map (prefixFullSupport k))) := by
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
  have hbase := prefix_base_coefficients k (nnlsBaseWeights (k+1))
    (nnls_base_projection_coefficient (k+1) _ (nnls_base_projection (k+1)))
  obtain ⟨u,V,_,_,_,hnew,_⟩ := prefix_trace k htail (replayInitialWeights k)
    (replayInitialWeights_projection k) hpos hcoef (nnlsBaseWeights (k+1)) hbase
  refine ⟨V,?_⟩
  rw [nnlsSlice_cons run.support 1 N hN,nnlsSlice_cons run.minorPath 0 N hN,
    List.map_cons,List.map_cons,hfirst.1,hfirst.2.1,List.map_cons,List.map_nil]
  have hstart : NNLSMajorStep (nnlsColumns (k+1)) Lift.target ∅ 0
      (prefixFullSupport k {none}) (nnlsBaseWeights (k+1)) [prefixFullSupport k {none}] := by
    simpa only [prefixFullSupport_base] using nnls_initial_step_exists (k+1)
  exact .step hstart hnew

/-- Universal level separation for actual complete next-level runs. Each
such run begins with a complete old NNLS execution, whose completed and
minor supports are padded exactly. The remaining execution starts at the
actual output weights of that prefix. No length, schedule, corral, or
entering choice is assumed. -/
theorem separated_full_run_decomposition (k : ℕ) {N : ℕ}
    (run : NNLSRun (nnlsColumns (k+1)) Lift.target N) :
    ∃ (B : Finset (Coord k)) (U : Coord k → ℝ) (Vm : Coord (k+1) → ℝ)
      (oldSupports : List (Finset (Coord k))) (oldPaths : List (List (Finset (Coord k))))
      (restSupports : List (Finset (Coord (k+1)))) (restPaths : List (List (Finset (Coord (k+1))))),
      NNLSTrace (nnlsColumns k) Lift.target ∅ 0 B U oldSupports oldPaths ∧
      (∀ i,0 ≤ nnlsGradient (nnlsColumns k) Lift.target B U i) ∧
      NNLSTrace (nnlsColumns (k+1)) Lift.target ∅ 0 (prefixFullSupport k B) Vm
        (oldSupports.map (prefixFullSupport k)) (oldPaths.map (List.map (prefixFullSupport k))) ∧
      NNLSTrace (nnlsColumns (k+1)) Lift.target (prefixFullSupport k B) Vm
        (run.support N) (run.weights N) restSupports restPaths ∧
      nnlsSlice run.support 1 N=oldSupports.map (prefixFullSupport k)++restSupports ∧
      nnlsSlice run.minorPath 0 N=oldPaths.map (List.map (prefixFullSupport k))++restPaths := by
  have hN := nnls_run_length_pos (k+1) run
  have hfirst := nnls_run_first_update (k+1) run
  have hsum : 1+(N-1)=N := by omega
  have htail : NNLSTrace (nnlsColumns (k+1)) Lift.target (run.support 1) (run.weights 1)
      (run.support N) (run.weights N) (nnlsSlice run.support 2 (N-1))
      (nnlsSlice run.minorPath 1 (N-1)) := by
    simpa only [hsum] using run.trace_between 1 (N-1) (by omega)
  have hX : run.support 1=prefixFullSupport k {none} := by rw [hfirst.1,prefixFullSupport_base]
  have hW := prefix_base_coefficients k (run.weights 1) hfirst.2.2.1
  have hbase : ∀ i∈({none} : Finset (Coord k)),nnlsBaseWeights k i=
      canonicalNNLSWeights (vertices k) (nnlsWeight k) {none} (replayInitialWeights k) i := by
    intro i _
    simp only [nnlsBaseWeights,canonicalNNLSWeights,replayInitialWeights_point]
  obtain ⟨B,U,Vm,oldSupports,oldPaths,restSupports,restPaths,hold,hstop,hprefix,hrest,hs,hps⟩ :=
    prefix_trace_decomposition k htail run.terminal {none} (replayInitialWeights k) hX
      (replayInitialWeights_projection k) hW (nnlsBaseWeights k) hbase
  have hstart : NNLSMajorStep (nnlsColumns (k+1)) Lift.target ∅ 0
      (prefixFullSupport k {none}) (run.weights 1) [prefixFullSupport k {none}] := by
    have h := run.step 0 hN
    simpa only [run.initial_support,run.initial_weights,hfirst.1,hfirst.2.1,prefixFullSupport_base] using h
  refine ⟨B,U,Vm,{none}::oldSupports,[{none}]::oldPaths,restSupports,restPaths,
    .step (nnls_initial_step_exists k) hold,hstop,.step hstart hprefix,hrest,?_,?_⟩
  · rw [nnlsSlice_cons run.support 1 N hN,hfirst.1,hs]
    simp only [List.map_cons,List.cons_append,prefixFullSupport_base]
  · rw [nnlsSlice_cons run.minorPath 0 N hN,hfirst.2.1,hps]
    simp only [List.map_cons,List.map_nil,List.cons_append,prefixFullSupport_base]

end
end SPLP.Simplex
