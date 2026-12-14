/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.ResetProjection

namespace SPLP
noncomputable section
variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ]

/-- Summation over any injective finite listing of precisely a maintained support. -/
theorem sum_indexing {M : Type} [AddCommMonoid M] (e : κ → ι)
    (he : Function.Injective e) (A : Finset ι) (hA : Set.range e=(↑A : Set ι)) (f : ι → M) :
    (∑ j,f (e j))=∑ i∈A,f i := by
  classical
  apply Finset.sum_bij (fun j _ => e j)
  · intro j _
    have h : e j∈Set.range e := Set.mem_range_self j
    rwa [hA] at h
  · intro i _ j _ hij
    exact he hij
  · intro i hi
    have hi' : i∈Set.range e := by rw [hA];exact hi
    obtain ⟨j,rfl⟩ := hi'
    exact ⟨j,Finset.mem_univ _,rfl⟩
  · intro j _
    rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem maintainedSet_indexing (p : ι → V) (e : κ → ι) (A : Finset ι)
    (hA : Set.range e=(↑A : Set ι)) :
    maintainedSet (p ∘ e) Finset.univ=maintainedSet p A := by
  simp only [maintainedSet,Finset.coe_univ,Set.image_univ,Set.range_comp,hA]

theorem weightedPoint_indexing (p : ι → V) (e : κ → ι)
    (he : Function.Injective e) (A : Finset ι) (hA : Set.range e=(↑A : Set ι)) (w : ι → ℝ) :
    weightedPoint (p ∘ e) Finset.univ (w ∘ e)=weightedPoint p A w := by
  exact sum_indexing e he A hA (fun i => w i • p i)

/-- Reindexing changes neither the actual affine optimization problem nor
its coefficients. Both implications hold for arbitrary real coefficients. -/
theorem affineProjection_indexing_iff (p : ι → V) (e : κ → ι)
    (he : Function.Injective e) (A : Finset ι) (hA : Set.range e=(↑A : Set ι)) (w : ι → ℝ) :
    AffineProjectionOn (p ∘ e) Finset.univ (w ∘ e) ↔ AffineProjectionOn p A w := by
  unfold AffineProjectionOn
  rw [show (∑ i∈Finset.univ,(w ∘ e) i)=(∑ i∈A,w i) from sum_indexing e he A hA w,
    maintainedSet_indexing p e A hA,weightedPoint_indexing p e he A hA w]

omit [Fintype κ] in
theorem affineProjectionOn_of_stationarity (p : ι → V) (A : Finset ι) (w : ι → ℝ)
    (hs : ∑ i∈A,w i=1) (t : ℝ) (hn : ∀ i∈A,inner ℝ (p i) (weightedPoint p A w)=t) :
    AffineProjectionOn p A w := by
  classical
  let e : A → ι := Subtype.val
  have hr : Set.range e=(↑A : Set ι) := by ext i;simp [e]
  have hs' : ∑ i : A,(w ∘ e) i=1 := (sum_indexing e Subtype.val_injective A hr w).trans hs
  have hn' (i : A) : inner ℝ ((p ∘ e) i) (∑ j,(w ∘ e) j • (p ∘ e) j)=t := by
    change inner ℝ (p i.val) (weightedPoint (p ∘ e) Finset.univ (w ∘ e))=t
    rw [weightedPoint_indexing p e Subtype.val_injective A hr w]
    exact hn i.val i.property
  exact (affineProjection_indexing_iff p e Subtype.val_injective A hr w).mp
    (Simplex.Reset.affine_projection_of_stationarity _ _ hs' t hn').1

omit [Fintype κ] in
theorem corral_on_of_positive_stationarity (p : ι → V) (hp : AffineIndependent ℝ p)
    (A : Finset ι) (w : ι → ℝ) (hs : ∑ i∈A,w i=1) (hw : ∀ i∈A,0<w i)
    (t : ℝ) (hn : ∀ i∈A,inner ℝ (p i) (weightedPoint p A w)=t) :
    IsCorralAt (maintainedSet p A) (weightedPoint p A w) := by
  classical
  let e : A → ι := Subtype.val
  have hr : Set.range e=(↑A : Set ι) := by ext i;simp [e]
  have hs' : ∑ i : A,(w ∘ e) i=1 := (sum_indexing e Subtype.val_injective A hr w).trans hs
  have hn' (i : A) : inner ℝ ((p ∘ e) i) (∑ j,(w ∘ e) j • (p ∘ e) j)=t := by
    change inner ℝ (p i.val) (weightedPoint (p ∘ e) Finset.univ (w ∘ e))=t
    rw [weightedPoint_indexing p e Subtype.val_injective A hr w]
    exact hn i.val i.property
  have hc := corral_of_positive_stationarity (p ∘ e) (hp.subtype _)
    (w ∘ e) (fun i => hw i.val i.property) hs' t hn'
  rw [← maintainedSet_univ (p ∘ e)] at hc
  change IsCorralAt (maintainedSet (p ∘ e) Finset.univ)
    (weightedPoint (p ∘ e) Finset.univ (w ∘ e)) at hc
  rwa [maintainedSet_indexing p e A hr,weightedPoint_indexing p e Subtype.val_injective A hr w] at hc

end
end SPLP
