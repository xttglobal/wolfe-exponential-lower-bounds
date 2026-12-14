/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.WolfeRun
import SPLP.CorrectionEmbedding

namespace SPLP
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq κ]

/-- An arbitrary finite prefix of the actual Wolfe algorithm. There is
no terminal test or promise that the prefix extends to a completed run. -/
structure WolfePrefix (oracle : E → E) (start : E) (N : ℕ) where
  point : ℕ → E
  corral : ℕ → Set E
  minorCount : ℕ → ℕ
  initial : point 0 = start
  initial_corral : corral 0 = {start}
  step : ∀ m < N, WolfeMajorCycle oracle (corral m) (point m)
    (corral (m+1)) (point (m+1)) (minorCount m)

def WolfeRun.toPrefix {oracle : E → E} {start : E} {N : ℕ} (run : WolfeRun oracle start N) :
    WolfePrefix oracle start N where
  point := run.point
  corral := run.corral
  minorCount := run.minorCount
  initial := run.initial
  initial_corral := run.initial_corral
  step := run.step

/-- Express an arbitrary executed Wolfe major cycle in fixed input labels.
The initial warm coefficients are forced by affine independence, rather
than assumed of the algorithm's arbitrary internal vertex listing. -/
theorem WolfeMajorCycle.fixed_labels {oracle : E → E} {C C' : Set E} {y y' : E} {n : ℕ}
    (run : WolfeMajorCycle oracle C y C' y' n)
    (q : κ → E) (hq : AffineIndependent ℝ q) (X : Finset κ) (W : κ → ℝ)
    (hX : maintainedSet q X = insert (oracle y) C)
    (hs : ∑ i ∈ X, W i = 1) (hw : weightedPoint q X W = y) :
    ∃ B U path, path.length = n ∧ CorrectionPath (AffineProjectionOn q) X W B U path ∧
      maintainedSet q B = C' ∧ weightedPoint q B U = y' := by
  obtain ⟨_,ι,hι,hdec,p,w,B,u,hr,hp,_,hsw,hwpoint,_,_,minor,hC,hy⟩ := run
  have hmem (j : ι) : ∃ i ∈ X, q i = p j := by
    have h : p j ∈ maintainedSet q X := by rw [hX,← hr]; exact Set.mem_range_self j
    exact h
  choose e heX heq using hmem
  have he : Function.Injective e := by
    intro a b hab
    apply hp.injective
    rw [← heq a,← heq b,hab]
  have hep : q ∘ e = p := funext heq
  have heXeq : (Finset.univ : Finset ι).image e = X := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact heX j
    · intro hi
      have hh : q i ∈ Set.range p := by rw [hr,← hX]; exact ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := hh
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hq.injective ((heq j).trans hj)⟩
  obtain ⟨path,hlen,hpath⟩ := minor.exists_path
  have hprojection (A : Finset ι) (Z : κ → ℝ) :
      AffineProjectionOn q (A.image e) Z ↔ AffineProjectionOn p A (Z ∘ e) := by
    rw [Embedding.affineProjection_image_iff q e he,hep]
  have hrun := Embedding.correction_path_image e he hprojection hpath
  rw [heXeq] at hrun
  have hsum : ∑ i ∈ X, Embedding.weights e w i = 1 := by
    rw [← heXeq,Finset.sum_image (fun a _ b _ h => he h)]
    simpa only [Embedding.weights_apply e he] using hsw
  have hpoint : weightedPoint q X (Embedding.weights e w) = y := by
    rw [← heXeq,Embedding.weightedPoint_image q e he,hep,Embedding.weights_comp e he]
    exact hwpoint
  have hweights : ∀ i ∈ X, W i = Embedding.weights e w i :=
    hq.eq_of_sum_eq_sum (hs.trans hsum.symm) (hw.trans hpoint.symm)
  refine ⟨B.image e,Embedding.weights e u,path.map (fun A => A.image e),by simp [hlen],
    hrun.warm_congr W hweights,?_,?_⟩
  · rw [Embedding.maintainedSet_image,hep]
    exact hC
  · rw [Embedding.weightedPoint_image q e he,hep,Embedding.weights_comp e he]
    exact hy

/-- A correction in fixed input labels is an execution of the existing
Wolfe relation, with exactly the same number of minor projections. -/
theorem WolfeMajorCycle.of_fixed_labels {oracle : E → E} {C C' : Set E} {y y' : E}
    (q : κ → E) (hq : AffineIndependent ℝ q) (X B : Finset κ) (W U : κ → ℝ)
    (path : List (Finset κ))
    (himp : inner ℝ (oracle y) y < ‖y‖^2)
    (hX : maintainedSet q X = insert (oracle y) C)
    (hnonneg : ∀ i ∈ X, 0 ≤ W i) (hs : ∑ i ∈ X, W i = 1)
    (hw : weightedPoint q X W = y)
    (hzero : ∀ i ∈ X, q i = oracle y → W i = 0)
    (hpos : ∀ i ∈ X, q i ≠ oracle y → 0 < W i)
    (run : CorrectionPath (AffineProjectionOn q) X W B U path)
    (hC : maintainedSet q B = C') (hy : weightedPoint q B U = y') :
    WolfeMajorCycle oracle C y C' y' path.length := by
  let e : X → κ := fun i => i.val
  have he : Function.Injective e := Subtype.val_injective
  have hXeq : (Finset.univ : Finset X).image e = X := by ext i; simp [e]
  obtain ⟨B',path',hB,hpath,hcorr⟩ := Embedding.correction_path_pullback e he
    (Embedding.affineProjection_image_iff q e he) run Finset.univ hXeq.symm
  have hr : Set.range (q ∘ e) = maintainedSet q X := by
    simpa only [hXeq,maintainedSet_univ] using (Embedding.maintainedSet_image q e Finset.univ).symm
  have hsum : ∑ i : X, W i.val = 1 := (Finset.sum_coe_sort X W).trans hs
  have hpt : weightedPoint (q ∘ e) Finset.univ (W ∘ e) = y := by
    rw [← Embedding.weightedPoint_image q e he,hXeq]
    exact hw
  have hn : path'.length = path.length := by rw [hpath,List.length_map]
  refine ⟨himp,X,inferInstance,inferInstance,q ∘ e,W ∘ e,B',U ∘ e,
    hr.trans hX,hq.subtype (↑X : Set κ),fun i => hnonneg i.val i.property,hsum,hpt,
    fun i => hzero i.val i.property,fun i => hpos i.val i.property,?_,?_,?_⟩
  · rw [← hn]
    exact hcorr.to_minor
  · rw [← Embedding.maintainedSet_image,← hB]
    exact hC
  · rw [← Embedding.weightedPoint_image q e he,← hB]
    exact hy

end
end SPLP
