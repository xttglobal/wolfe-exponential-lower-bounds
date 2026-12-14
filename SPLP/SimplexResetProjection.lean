/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexResetFamily

namespace SPLP.Simplex
noncomputable section

/-- Every nonempty subset of the literal old terminal support has the exact
reset projection, with all geometric hypotheses discharged. -/
theorem subset_reset_projection_formula (k : ℕ) (I : Finset (TerminalIndex k)) (hI : I.Nonempty) :
    ∃ (u : I → ℝ) (q : ℝ), (∀ i,0<u i) ∧ (∑ i,u i=1) ∧ a k≤q ∧
      AffineProjectionOn (subsetResetFamily k I) Finset.univ
        (Reset.resetWeights u (Reset.beta (a k) (height (k+1)) (oscillation (k+1)) q)
          (Reset.gamma (a k) (height (k+1)) (oscillation (k+1)) q)) ∧
      (∀ w,AffineProjectionOn (subsetResetFamily k I) Finset.univ w →
        w=Reset.resetWeights u (Reset.beta (a k) (height (k+1)) (oscillation (k+1)) q)
          (Reset.gamma (a k) (height (k+1)) (oscillation (k+1)) q)) := by
  classical
  obtain ⟨u,hupos,hs,hq,hn⟩ := terminal_subset_coefficients k I hI
  let q : ℝ := ‖∑ i,u i • terminalVertex k i.val‖^2
  let v : I → Space (k+1) := fun i => pad k (terminalVertex k i.val)
  have hpoint : (∑ i,u i • v i)=pad k (∑ i,u i • terminalVertex k i.val) := by
    change (∑ i,u i • padLinear k (terminalVertex k i.val))=padLinear k _
    rw [map_sum]
    simp only [map_smul]
  have hvz (i : I) : inner ℝ (v i) (∑ j,u j • v j)=q := by
    rw [hpoint]
    exact (pad_inner k _ _).trans (hn i)
  have hvp (i : I) : inner ℝ (v i) (p (Fin.last k))=a k/2 := by
    rw [pad_inner_new_p,terminal_inner_optimum]
    rw [← terminalVertex_range]
    exact Set.mem_range_self i.val
  have hvs (i : I) : inner ℝ (v i) (s (Fin.last k))=0 := pad_inner_new_s k _
  have hind : AffineIndependent ℝ (Reset.resetVertices v (p (Fin.last k)) (s (Fin.last k))) := by
    simpa only [subsetResetFamily_eq] using subsetResetFamily_affineIndependent k I
  refine ⟨u,q,hupos,hs,hq,?_,?_⟩
  · rw [subsetResetFamily_eq]
    exact (Reset.reset_affine_projection v u _ _ (a_pos k) (height_pos _) hq hs hvz hvp hvs
      (new_p_inner_self k) (new_s_inner_self k) (new_p_inner_s k)).1
  · intro w hw
    rw [subsetResetFamily_eq] at hw
    exact Reset.reset_projection_unique v u _ _ hind (a_pos k) (height_pos _) hq hs hvz hvp hvs
      (new_p_inner_self k) (new_s_inner_self k) (new_p_inner_s k) hw

/-- Every actual projection on an arbitrary nonempty remaining terminal
subset and the new pair has the strict signs required by the deletion loop. -/
theorem subset_reset_projection_signs (k : ℕ) (I : Finset (TerminalIndex k)) (hI : I.Nonempty)
    {w : Option (Option I) → ℝ} (hw : AffineProjectionOn (subsetResetFamily k I) Finset.univ w) :
    (∀ i,w (some (some i))<0) ∧ 0<w (some none) ∧ 0<w none := by
  obtain ⟨u,q,hupos,_,hq,_,huniq⟩ := subset_reset_projection_formula k I hI
  rw [huniq w hw]
  obtain ⟨_,hb,hγ,hs⟩ := Reset.printed_reset_projection_signs k hq
  exact ⟨fun i => mul_neg_of_neg_of_pos hb (hupos i),hγ,hs⟩

end
end SPLP.Simplex
