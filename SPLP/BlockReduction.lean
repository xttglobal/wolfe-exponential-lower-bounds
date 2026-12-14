/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.BlockOracle
import SPLP.BlockVertices
import SPLP.GreedyOrder
import SPLP.WolfePullback

namespace SPLP.Block
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The printed coordinate map is affine on the entire ambient space. -/
def coordinateAffine (σ : ι → ℝ) : EuclideanSpace ℝ (ι ⊕ ι) →ᵃ[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun x => WithLp.toLp 2 (fun j => x (.inl j))
     map_add' := by intro x y; ext j; rfl
     map_smul' := by intro a x; ext j; rfl } :
       EuclideanSpace ℝ (ι ⊕ ι) →ₗ[ℝ] EuclideanSpace ℝ ι).toAffineMap +
    AffineMap.const ℝ _ (WithLp.toLp 2 (fun j => -σ j/2))

omit [DecidableEq ι] in
theorem coordinateAffine_apply (σ : ι → ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    coordinateAffine σ x = coordinates σ x := by
  ext j
  change x (.inl j) + -σ j/2 = x (.inl j)-σ j/2
  ring

theorem embedding_coordinates_of_mem {A B σ : ι → ℝ} {x : EuclideanSpace ℝ (ι ⊕ ι)}
    (hx : x ∈ basePolytope (setFunction A B σ)) : embedding σ (coordinates σ x) = x := by
  rw [basePolytope_eq_image] at hx
  obtain ⟨s,_,rfl⟩ := hx
  rw [coordinates_embedding]

theorem coordinates_bijOn (A B σ : ι → ℝ) :
    Set.BijOn (coordinates σ) (basePolytope (setFunction A B σ)) (coordinateBox A B σ) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [basePolytope_eq_image] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    simpa using hs
  · intro x hx y hy he
    rw [← embedding_coordinates_of_mem hx,← embedding_coordinates_of_mem hy,he]
  · intro s hs
    refine ⟨embedding σ s,?_,coordinates_embedding σ s⟩
    rw [basePolytope_eq_image]
    exact ⟨s,hs,rfl⟩

theorem coordinates_vertices (A B σ : ι → ℝ) (h : ∀ j, σ j ≤ A j+B j) :
    coordinates σ '' (basePolytope (setFunction A B σ)).extremePoints ℝ =
      (coordinateBox A B σ).extremePoints ℝ := by
  rw [basePolytope_extremePoints A B σ h,Set.image_image,coordinateBox_extremePoints A B σ h]
  simp only [coordinates_embedding,Set.image_id']

theorem inner_coordinates {A B σ : ι → ℝ} {x y : EuclideanSpace ℝ (ι ⊕ ι)}
    (hx : x ∈ basePolytope (setFunction A B σ)) (hy : y ∈ basePolytope (setFunction A B σ)) :
    inner ℝ x y = 2*inner ℝ (coordinates σ x) (coordinates σ y)+∑ j, σ j^2/2 := by
  have he := inner_embedding σ (coordinates σ x) (coordinates σ y)
  rwa [embedding_coordinates_of_mem hx,embedding_coordinates_of_mem hy] at he

/-- The affine-hull restriction implies all block-total equations, including
 degenerate blocks and empty index types. -/
theorem affineHull_block_totals (A B σ : ι → ℝ) {y : EuclideanSpace ℝ (ι ⊕ ι)}
    (hy : y ∈ affineSpan ℝ (basePolytope (setFunction A B σ))) :
    ∀ j, y (.inl j)+y (.inr j)=σ j := by
  rw [basePolytope_eq_image,← AffineSubspace.map_span] at hy
  obtain ⟨s,_,rfl⟩ := AffineSubspace.mem_map.mp hy
  intro j
  simp only [embedding_inl,embedding_inr]
  ring

/-- Every order-based greedy choice has exactly the printed sign/tie rule
 when its objective lies in the affine hull of the base. -/
theorem orderOracle_coordinates (A B σ : ι → ℝ) (tie : ι ⊕ ι → ℕ)
    (htie : Function.Injective tie) {y : EuclideanSpace ℝ (ι ⊕ ι)}
    (hy : y ∈ affineSpan ℝ (basePolytope (setFunction A B σ))) (j : ι) :
    coordinates σ (greedyVertex (setFunction A B σ) (sortedRank y tie)) j =
      if 0 < coordinates σ y j ∨
        (coordinates σ y j = 0 ∧ tie (.inr j)<tie (.inl j))
      then σ j/2-B j else A j-σ j/2 := by
  rw [greedy_eq_embedding A B σ _ (sortedRank_injective y tie htie),coordinates_embedding]
  have hsort := sortedRank_sorted y tie htie (.inr j) (.inl j)
  have hprice := price_difference σ y (affineHull_block_totals A B σ hy) j
  have he : sortedRank y tie (.inr j)<sortedRank y tie (.inl j) ↔
      0<coordinates σ y j ∨ (coordinates σ y j=0 ∧ tie (.inr j)<tie (.inl j)) := by
    rw [hsort]
    constructor
    · rintro (h | ⟨h,ht⟩)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith,ht⟩
    · rintro (h | ⟨h,ht⟩)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith,ht⟩
  change (if sortedRank y tie (.inr j)<sortedRank y tie (.inl j)
    then σ j/2-B j else A j-σ j/2) = _
  simp only [he]

/-- The corresponding box oracle for any given base-polytope oracle. -/
def coordinateOracle (σ : ι → ℝ)
    (oracle : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι))
    (s : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  coordinates σ (oracle (embedding σ s))

theorem coordinateOracle_correspondence {A B σ : ι → ℝ}
    (oracle : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι))
    (hmem : ∀ y, oracle y ∈ basePolytope (setFunction A B σ)) (s : EuclideanSpace ℝ ι) :
    oracle (embedding σ s) = embedding σ (coordinateOracle σ oracle s) :=
  (embedding_coordinates_of_mem (hmem (embedding σ s))).symm

theorem coordinateOracle_minimizes {A B σ : ι → ℝ}
    (oracle : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι))
    (hmem : ∀ y, oracle y ∈ basePolytope (setFunction A B σ))
    (hmin : ∀ y z, z ∈ basePolytope (setFunction A B σ) → inner ℝ (oracle y) y ≤ inner ℝ z y)
    (s : EuclideanSpace ℝ ι) :
    coordinateOracle σ oracle s ∈ coordinateBox A B σ ∧
    ∀ t ∈ coordinateBox A B σ, inner ℝ (coordinateOracle σ oracle s) s ≤ inner ℝ t s := by
  refine ⟨(coordinates_bijOn A B σ).mapsTo (hmem _),?_⟩
  intro t ht
  have ht' : embedding σ t ∈ basePolytope (setFunction A B σ) := by
    rw [basePolytope_eq_image]
    exact ⟨t,ht,rfl⟩
  have h := hmin (embedding σ s) _ ht'
  rw [coordinateOracle_correspondence oracle hmem s,inner_embedding,inner_embedding] at h
  linarith

/-- Pull back any complete legal base execution, with duration unconstrained. -/
def pullbackBaseRun {A B σ : ι → ℝ}
    (oracle : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι))
    (hmem : ∀ y, oracle y ∈ basePolytope (setFunction A B σ))
    {v : EuclideanSpace ℝ (ι ⊕ ι)} (hv : v ∈ basePolytope (setFunction A B σ))
    {N : ℕ} (run : WolfeRun oracle v N) : WolfeRun (coordinateOracle σ oracle) (coordinates σ v) N :=
  (transfer σ).pullbackRun (coordinates σ) (coordinates_embedding σ)
    (coordinateOracle_correspondence oracle hmem)
    (by simpa only [transfer,embedding_coordinates_of_mem hv] using run)

/-- Conversely every corresponding box execution gives a base execution
 with the identical major-cycle duration and every minor-cycle count. -/
def mapBoxRun {A B σ : ι → ℝ}
    (oracle : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι))
    (hmem : ∀ y, oracle y ∈ basePolytope (setFunction A B σ))
    {s : EuclideanSpace ℝ ι} {N : ℕ}
    (run : WolfeRun (coordinateOracle σ oracle) s N) : WolfeRun oracle (embedding σ s) N :=
  (transfer σ).mapRun (coordinateOracle_correspondence oracle hmem) run

/-- Exact affine projections, ratios, support paths and deletions agree,
 for arbitrary finite vertex labels and either permitted zero-deletion choice. -/
theorem base_correctionPath_iff {κ : Type} [DecidableEq κ] {A B σ : ι → ℝ}
    (p : κ → EuclideanSpace ℝ (ι ⊕ ι)) (hp : ∀ i, p i ∈ basePolytope (setFunction A B σ))
    (I J : Finset κ) (w u : κ → ℝ) (path : List (Finset κ)) :
    CorrectionPath (AffineProjectionOn p) I w J u path ↔
      CorrectionPath (AffineProjectionOn (coordinates σ ∘ p)) I w J u path := by
  have he : (transfer σ).map ∘ (coordinates σ ∘ p) = p :=
    funext (fun i => embedding_coordinates_of_mem (hp i))
  have h := (transfer σ).correctionPath_iff (coordinates σ ∘ p) I J w u path
  rwa [he] at h

/-- Complete execution correspondence on every executed state, including the
 terminal state, and with exactly the same insertion/projection counts. -/
theorem base_run_correspondence {A B σ : ι → ℝ}
    (oracle : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι))
    (hmem : ∀ y, oracle y ∈ basePolytope (setFunction A B σ))
    {v : EuclideanSpace ℝ (ι ⊕ ι)} (hv : v ∈ basePolytope (setFunction A B σ))
    {N : ℕ} (run : WolfeRun oracle v N) :
    ∃ boxRun : WolfeRun (coordinateOracle σ oracle) (coordinates σ v) N,
      (∀ m, boxRun.point m = coordinates σ (run.point m) ∧
        boxRun.corral m = coordinates σ '' run.corral m ∧ boxRun.minorCount m = run.minorCount m) ∧
      ∀ m≤N, embedding σ (boxRun.point m) = run.point m ∧
        embedding σ '' boxRun.corral m = run.corral m := by
  rw [basePolytope_eq_image] at hv
  obtain ⟨s,_,rfl⟩ := hv
  rw [coordinates_embedding]
  let r := (transfer σ).pullbackRun (coordinates σ) (coordinates_embedding σ)
    (coordinateOracle_correspondence oracle hmem) run
  refine ⟨r,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
  intro m hm
  have h := (transfer σ).run_in_image (coordinates σ) (coordinates_embedding σ)
    (coordinateOracle_correspondence oracle hmem) run m hm
  exact ⟨h.2,h.1⟩

theorem base_projection_iff {κ : Type} {A B σ : ι → ℝ}
    (p : κ → EuclideanSpace ℝ (ι ⊕ ι)) (hp : ∀ i, p i ∈ basePolytope (setFunction A B σ))
    (I : Finset κ) (w : κ → ℝ) :
    AffineProjectionOn p I w ↔ AffineProjectionOn (coordinates σ ∘ p) I w := by
  have he : (transfer σ).map ∘ (coordinates σ ∘ p) = p :=
    funext (fun i => embedding_coordinates_of_mem (hp i))
  have h := (transfer σ).projection_iff (coordinates σ ∘ p) I w
  rwa [he] at h

theorem affineHull_tie_iff (A B σ : ι → ℝ) {y : EuclideanSpace ℝ (ι ⊕ ι)}
    (hy : y ∈ affineSpan ℝ (basePolytope (setFunction A B σ))) (j : ι) :
    endpointGap A B σ y j = 0 ↔
      (σ j/2-B j=A j-σ j/2) ∨ coordinates σ y j=0 :=
  endpoints_tie_iff_coordinate A B σ y (affineHull_block_totals A B σ hy) j

/-- All coordinate boxes arise from normalized two-element blocks; the
 construction includes zero widths as well as the strict case in the paper. -/
theorem coordinateBox_from_bounds (l u : ι → ℝ) :
    coordinateBox u (-l) 0 = {x : EuclideanSpace ℝ ι | ∀ j, l j≤x j ∧ x j≤u j} := by
  ext x
  simp [coordinateBox]

end
end SPLP.Block
