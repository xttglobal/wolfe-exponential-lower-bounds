/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPrefixMajor
import SPLP.NNLSTrace

namespace SPLP
noncomputable section

theorem nnlsGradient_congr_weights {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : κ → E) (b : E) (A : Finset κ) (w u : κ → ℝ)
    (h : ∀ i∈A,w i=u i) (i : κ) : nnlsGradient p b A w i=nnlsGradient p b A u i := by
  have hp : weightedPoint p A w=weightedPoint p A u := Finset.sum_congr rfl (fun i hi => by rw [h i hi])
  simp only [nnlsGradient,hp]

namespace Simplex

/-- Every old execution segment occurs unchanged in the larger input,
including the actual coefficients connecting successive corrections. -/
theorem prefix_trace (k : ℕ)
    {A B : Finset (Coord k)} {W U : Coord k → ℝ}
    {supports : List (Finset (Coord k))} {paths : List (List (Finset (Coord k)))}
    (run : NNLSTrace (nnlsColumns k) Lift.target A W B U supports paths)
    (a : Coord k → ℝ) (ha : AffineProjectionOn (vertices k) A a)
    (hpos : ∀ i∈A,0<a i)
    (hW : ∀ i∈A,W i=canonicalNNLSWeights (vertices k) (nnlsWeight k) A a i)
    (V : Coord (k+1) → ℝ) (hV : ∀ i∈prefixFullSupport k A,V i=prefixFullWarm k A a i) :
    ∃ (u : Coord k → ℝ) (Vout : Coord (k+1) → ℝ),
      AffineProjectionOn (vertices k) B u ∧ (∀ i∈B,0<u i) ∧
      (∀ i∈B,U i=canonicalNNLSWeights (vertices k) (nnlsWeight k) B u i) ∧
      NNLSTrace (nnlsColumns (k+1)) Lift.target (prefixFullSupport k A) V
        (prefixFullSupport k B) Vout (supports.map (prefixFullSupport k))
        (paths.map (List.map (prefixFullSupport k))) ∧
      (∀ i∈prefixFullSupport k B,Vout i=prefixFullWarm k B u i) := by
  induction run generalizing a V with
  | nil => exact ⟨a,V,ha,hpos,hW,.nil,hV⟩
  | @step A W B U C Z path supports paths major tail ih =>
    have major' := major.warm_congr
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) (fun i hi => (hW i hi).symm)
    obtain ⟨u,Vmid,hu,hupos,hU,hmajor,hVmid⟩ := prefix_major_step k A a ha major'
    obtain ⟨v,Vout,hv,hvpos,hZ,htail,hVout⟩ := ih u hu hupos hU Vmid hVmid
    exact ⟨v,Vout,hv,hvpos,hZ,.step (hmajor.warm_congr V hV) htail,hVout⟩

/-- Every terminal larger execution starting at an old state splits into
a complete old execution followed by the rest. The splitting point is
derived from the old stopping test; neither its time nor any support is
assumed. All recorded minor paths are included in the decomposition. -/
theorem prefix_trace_decomposition (k : ℕ)
    {X C : Finset (Coord (k+1))} {W Z : Coord (k+1) → ℝ}
    {supports : List (Finset (Coord (k+1)))} {paths : List (List (Finset (Coord (k+1))))}
    (run : NNLSTrace (nnlsColumns (k+1)) Lift.target X W C Z supports paths)
    (stop : ∀ i,0 ≤ nnlsGradient (nnlsColumns (k+1)) Lift.target C Z i)
    (A : Finset (Coord k)) (a : Coord k → ℝ) (hX : X=prefixFullSupport k A)
    (ha : AffineProjectionOn (vertices k) A a)
    (hW : ∀ i∈prefixFullSupport k A,W i=prefixFullWarm k A a i)
    (V : Coord k → ℝ) (hV : ∀ i∈A,V i=canonicalNNLSWeights (vertices k) (nnlsWeight k) A a i) :
    ∃ (B : Finset (Coord k)) (U : Coord k → ℝ) (Vm : Coord (k+1) → ℝ)
      (oldSupports : List (Finset (Coord k))) (oldPaths : List (List (Finset (Coord k))))
      (restSupports : List (Finset (Coord (k+1)))) (restPaths : List (List (Finset (Coord (k+1))))),
      NNLSTrace (nnlsColumns k) Lift.target A V B U oldSupports oldPaths ∧
      (∀ i,0 ≤ nnlsGradient (nnlsColumns k) Lift.target B U i) ∧
      NNLSTrace (nnlsColumns (k+1)) Lift.target (prefixFullSupport k A) W
        (prefixFullSupport k B) Vm (oldSupports.map (prefixFullSupport k))
        (oldPaths.map (List.map (prefixFullSupport k))) ∧
      NNLSTrace (nnlsColumns (k+1)) Lift.target (prefixFullSupport k B) Vm C Z restSupports restPaths ∧
      supports=oldSupports.map (prefixFullSupport k)++restSupports ∧
      paths=oldPaths.map (List.map (prefixFullSupport k))++restPaths := by
  induction run generalizing A a V with
  | @nil X W =>
    refine ⟨A,V,W,[],[],[],[],.nil,?_,.nil,?_,rfl,rfl⟩
    · intro i
      rw [nnlsGradient_congr_weights _ _ _ V _ hV,canonical_old_gradient k A a ha.1]
      have h := stop (padIndex k i)
      rw [hX,nnlsGradient_congr_weights _ _ _ W _ hW,
        prefixFullWarm_gradient k A a ha.1,padded_old_price] at h
      exact h
    · rw [← hX]
      exact .nil
  | @step X W Y T C Z path supports paths major tail ih =>
    by_cases ht : ∀ i,0 ≤ nnlsPrice k (weightedPoint (vertices k) A a) i
    · refine ⟨A,V,W,[],[],Y::supports,path::paths,.nil,?_,.nil,?_,rfl,rfl⟩
      · intro i
        rw [nnlsGradient_congr_weights _ _ _ V _ hV,canonical_old_gradient k A a ha.1]
        exact ht i
      · rw [← hX]
        exact .step major tail
    · have hnegative : ∃ i,nnlsPrice k (weightedPoint (vertices k) A a) i<0 := by
        push Not at ht
        exact ht
      have major' := major
      rw [hX] at major'
      have major'' := major'.warm_congr (prefixFullWarm k A a) (fun i hi => (hW i hi).symm)
      obtain ⟨B,u,U,oldpath,hY,hpath,hu,_,hU,hmajor,hT⟩ :=
        prefix_major_step_pullback k A a ha hnegative major''
      obtain ⟨D,Vout,Vm,oldSupports,oldPaths,restSupports,restPaths,
        hold,hstop,hprefix,hrest,hs,hps⟩ := ih stop B u hY hu hT U hU
      refine ⟨D,Vout,Vm,B::oldSupports,oldpath::oldPaths,restSupports,restPaths,
        .step (hmajor.warm_congr V hV) hold,hstop,?_,hrest,?_,?_⟩
      · have hm := major
        rw [hX,hY,hpath] at hm
        exact .step hm hprefix
      · simp only [List.map_cons,List.cons_append,hY,hs]
      · simp only [List.map_cons,List.cons_append,hpath,hps]

end Simplex
end
end SPLP
