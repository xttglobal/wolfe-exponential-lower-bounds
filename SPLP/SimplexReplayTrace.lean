/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexReplayMajorPullback
import SPLP.NNLSTrace

namespace SPLP.Simplex
noncomputable section

/-- Entire finite actual NNLS executions replay, preserving the completed
supports and all complete minor paths. The endpoint coefficients are kept
on their actual supports, so this theorem composes without a restart. -/
theorem replay_trace (k : ℕ)
    {A B : Finset (Coord k)} {W U : Coord k → ℝ}
    {supports : List (Finset (Coord k))} {paths : List (List (Finset (Coord k)))}
    (run : NNLSTrace (nnlsColumns k) Lift.target A W B U supports paths)
    (a : Coord k → ℝ) (ha : AffineProjectionOn (vertices k) A a)
    (hpos : ∀ i∈A,0<a i)
    (hW : ∀ i∈A,W i=canonicalNNLSWeights (vertices k) (nnlsWeight k) A a i)
    (V : Coord (k+1) → ℝ) (hV : ∀ i∈replayFullSupport k A,V i=replayFullWarm k A a i) :
    ∃ (u : Coord k → ℝ) (Vout : Coord (k+1) → ℝ),
      AffineProjectionOn (vertices k) B u ∧ (∀ i∈B,0<u i) ∧
      (∀ i∈B,U i=canonicalNNLSWeights (vertices k) (nnlsWeight k) B u i) ∧
      NNLSTrace (nnlsColumns (k+1)) Lift.target (replayFullSupport k A) V
        (replayFullSupport k B) Vout (supports.map (replayFullSupport k))
        (paths.map (List.map (replayFullSupport k))) ∧
      (∀ i∈replayFullSupport k B,Vout i=replayFullWarm k B u i) := by
  induction run generalizing a V with
  | nil => exact ⟨a,V,ha,hpos,hW,.nil,hV⟩
  | @step A W B U C Z path supports paths major tail ih =>
    have major' := major.warm_congr
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) (fun i hi => (hW i hi).symm)
    obtain ⟨u,Vmid,hu,hupos,hU,hmajor,hVmid⟩ :=
      replay_major_step k A a ha.1 (fun i hi => (hpos i hi).le) major'
    obtain ⟨v,Vout,hv,hvpos,hZ,htail,hVout⟩ := ih u hu hupos hU Vmid hVmid
    exact ⟨v,Vout,hv,hvpos,hZ,.step (hmajor.warm_congr V hV) htail,hVout⟩

/-- Conversely, an arbitrary actual full-input execution beginning at a
replay state is the image of an old execution. No old support schedule or
number of steps is postulated. -/
theorem replay_trace_pullback (k : ℕ)
    {X C : Finset (Coord (k+1))} {W Z : Coord (k+1) → ℝ}
    {supports : List (Finset (Coord (k+1)))} {paths : List (List (Finset (Coord (k+1))))}
    (run : NNLSTrace (nnlsColumns (k+1)) Lift.target X W C Z supports paths)
    (A : Finset (Coord k)) (a : Coord k → ℝ) (hX : X=replayFullSupport k A)
    (ha : AffineProjectionOn (vertices k) A a) (hpos : ∀ i∈A,0<a i)
    (hW : ∀ i∈replayFullSupport k A,W i=replayFullWarm k A a i)
    (V : Coord k → ℝ) (hV : ∀ i∈A,V i=canonicalNNLSWeights (vertices k) (nnlsWeight k) A a i) :
    ∃ (B : Finset (Coord k)) (u U : Coord k → ℝ)
      (oldSupports : List (Finset (Coord k))) (oldPaths : List (List (Finset (Coord k)))),
      C=replayFullSupport k B ∧ supports=oldSupports.map (replayFullSupport k) ∧
      paths=oldPaths.map (List.map (replayFullSupport k)) ∧
      AffineProjectionOn (vertices k) B u ∧ (∀ i∈B,0<u i) ∧
      (∀ i∈B,U i=canonicalNNLSWeights (vertices k) (nnlsWeight k) B u i) ∧
      NNLSTrace (nnlsColumns k) Lift.target A V B U oldSupports oldPaths ∧
      (∀ i∈replayFullSupport k B,Z i=replayFullWarm k B u i) := by
  induction run generalizing A a V with
  | nil => exact ⟨A,a,V,[],[],hX,rfl,rfl,ha,hpos,hV,.nil,hW⟩
  | @step X W Y T C Z path supports paths major tail ih =>
    have major' := major
    rw [hX] at major'
    have major'' := major'.warm_congr (replayFullWarm k A a) (fun i hi => (hW i hi).symm)
    obtain ⟨B,u,U,oldpath,hY,hpath,hu,hupos,hU,hmajor,hT⟩ :=
      replay_major_step_pullback k A a ha.1 (fun i hi => (hpos i hi).le) major''
    obtain ⟨D,v,Vout,oldSupports,oldPaths,hC,hs,hps,hv,hvpos,hVout,htail,hZ⟩ :=
      ih B u hY hu hupos hT U hU
    refine ⟨D,v,Vout,B::oldSupports,oldpath::oldPaths,hC,?_,?_,hv,hvpos,hVout,?_,hZ⟩
    · simp only [List.map_cons,hY,hs]
    · simp only [List.map_cons,hpath,hps]
    · exact .step (hmajor.warm_congr V hV) htail

end
end SPLP.Simplex
