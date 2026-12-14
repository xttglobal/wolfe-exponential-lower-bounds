/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorRunPullback

namespace SPLP.Anchor
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- An anchored stable state at any index of an executed prefix remains
an anchored stable state. Initialization need not be at the anchor. -/
theorem prefix_state_from {p : κ → E} {b : E} (hp : LinearIndependent ℝ p)
    {R L : ℝ} (hL : 0 ≤ L) (hR : R=2*(1+Fintype.card κ*L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i|≤L)
    {o : E → E} (ho : IsVertexLinopt (vertices p b R) o)
    {start : E} {N : ℕ} (run : WolfePrefix o start N)
    {m₀ : ℕ} {A : Finset κ} {w : κ → ℝ}
    (hw : LeastSquaresProjectionOn p b A w) (hpos : ∀ i ∈ A, 0<w i)
    (hC : run.corral m₀=maintainedSet (vertices p b R) (support A))
    (hy : run.point m₀=weightedPoint p A w-b)
    (m : ℕ) (hm₀ : m₀≤m) (hm : m≤N) :
    ∃ B u, LeastSquaresProjectionOn p b B u ∧ (∀ i ∈ B,0<u i) ∧
      run.corral m=maintainedSet (vertices p b R) (support B) ∧ run.point m=weightedPoint p B u-b := by
  induction m, hm₀ using Nat.le_induction with
  | base => exact ⟨A,w,hw,hpos,hC,hy⟩
  | succ m hle ih =>
    obtain ⟨B,u,hu,hupos,hB,hpoint⟩ := ih (by omega)
    have hs := run.step m (by omega)
    rw [hB,hpoint] at hs
    obtain ⟨B',u',path,hmajor,_,hB',hpoint'⟩ := major_pullback hp hL hR hproj ho hu hs
    exact ⟨B',u',hmajor.output_projection.1,hmajor.output_projection.2,hB',hpoint'⟩

/-- Every support in an actual anchored minor-correction path retains
the anchor, including the intermediate supports before acceptance. -/
theorem correction_anchor_retained {p : κ → E} {b : E} {R L : ℝ}
    (hL : 0≤L) (hR : R=2*(1+Fintype.card κ*L))
    (hproj : ∀ A z, LeastSquaresProjectionOn p b A z → ∀ i ∈ A, |z i|≤L)
    {A : Finset κ} {w : κ → ℝ} {Y : Finset (Option κ)} {U : Option κ → ℝ}
    {path : List (Finset (Option κ))}
    (run : CorrectionPath (AffineProjectionOn (vertices p b R)) (support A) (weights R A w) Y U path)
    (hw : ∀ i ∈ A, |w i|≤L) : none ∈ Y ∧ ∀ X ∈ path, none ∈ X := by
  obtain ⟨B,u,oldPath,hY,_,hpath,_⟩ := correction_pullback hL hR hproj run A w rfl (fun _ _ => rfl) hw
  refine ⟨by rw [hY]; exact none_mem B,?_⟩
  intro X hX
  rw [hpath] at hX
  obtain ⟨B',_,rfl⟩ := List.mem_map.mp hX
  exact none_mem B'

end
end SPLP.Anchor
