/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.StarWeights

namespace SPLP.Star
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- The printed independence condition on the lowering vectors implies
affine independence of the actual vertices. -/
theorem affineIndependent_of_lowerings (p : κ → EuclideanSpace ℝ ι) (a : κ)
    (ha : p a = ones)
    (hlin : LinearIndependent ℝ (fun i : {i : κ // i ≠ a} => ones - p i.val)) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p a]
  convert hlin.neg using 1
  funext i
  simp only [vsub_eq_sub, ha, Pi.neg_apply, neg_sub]

/-- General rank-one transfer, starting from the two actual affine minima
and their barycentric representations. The lowering-vector independence is
the manuscript's hypothesis, not an assumed coefficient correspondence. -/
theorem rank_one_transfer (p : κ → EuclideanSpace ℝ ι) (a : κ) (ha : p a = ones)
    (hlin : LinearIndependent ℝ (fun i : {i : κ // i ≠ a} => ones - p i.val))
    (y₀ y₁ : EuclideanSpace ℝ ι) (w z : κ → ℝ)
    (hws : ∑ i, w i = 1) (hzs : ∑ i, z i = 1)
    (hw : ∑ i, w i • p i = y₀) (hz : ∑ i, z i • p i = y₁)
    (hmin₀ : ∀ v ∈ affineSpan ℝ (Set.range p), ‖y₀‖ ≤ ‖v‖)
    (hmin₁ : ∀ v ∈ affineSpan ℝ (Set.range (embedding ∘ p)), ‖embedding y₁‖ ≤ ‖v‖) :
    ‖y₀‖ ^ 2 < (Fintype.card ι : ℝ) + 1 ∧
    1 ≤ factor y₀ ∧
    y₁ = factor y₀ • y₀ + (1 - factor y₀) • ones ∧
    (∀ i, i ≠ a → z i = factor y₀ * w i) ∧
    z a = 1 - factor y₀ * (1 - w a) ∧
    z a = (((Fintype.card ι : ℝ) + 1) * w a - ‖y₀‖ ^ 2) /
      ((Fintype.card ι : ℝ) + 1 - ‖y₀‖ ^ 2) ∧
    (0 < z a ↔ 0 < ((Fintype.card ι : ℝ) + 1) * w a - ‖y₀‖ ^ 2) ∧
    (z a = 0 ↔ ((Fintype.card ι : ℝ) + 1) * w a - ‖y₀‖ ^ 2 = 0) ∧
    (z a < 0 ↔ ((Fintype.card ι : ℝ) + 1) * w a - ‖y₀‖ ^ 2 < 0) ∧
    (∀ i, y₁ i + total y₁ = factor y₀ * y₀ i) ∧
    (∀ v, inner ℝ (embedding v) (embedding y₁) = factor y₀ * inner ℝ v y₀) := by
  have hind := affineIndependent_of_lowerings p a ha hlin
  have hy₀ : y₀ ∈ affineSpan ℝ (Set.range p) := by
    rw [← hw]
    simpa only [weightedPoint, maintainedSet_univ] using
      weightedPoint_mem_affineSpan (p := p) (A := Finset.univ) hws
  have hu : (ones : EuclideanSpace ℝ ι) ∈ affineSpan ℝ (Set.range p) := by
    rw [← ha]
    exact mem_affineSpan ℝ (Set.mem_range_self a)
  obtain ⟨hs, hη, _⟩ := projection_data _ hu hy₀ hmin₀
  have hzembed : (∑ i, z i • embedding (p i)) = embedding y₁ := by
    simpa only [map_sum, map_smul] using congrArg embedding hz
  have hzeq := transformedWeights_unique p hind a ha w hws hw hmin₀ z hzs
    (by simpa only [hzembed] using hmin₁)
  have hy₁ : y₁ = transformedPoint y₀ := by
    rw [← hz, hzeq]
    exact transformedWeights_combination y₀ a w p ha hw
  have hd : 0 < (Fintype.card ι : ℝ) + 1 - ‖y₀‖ ^ 2 := by linarith
  have hfrac : z a = (((Fintype.card ι : ℝ) + 1) * w a - ‖y₀‖ ^ 2) /
      ((Fintype.card ι : ℝ) + 1 - ‖y₀‖ ^ 2) := by
    rw [hzeq]
    exact transformedWeights_start_fraction hη a w
  refine ⟨by linarith, factor_ge_one hη, hy₁, ?_, ?_, hfrac, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hzeq]
    exact transformedWeights_away y₀ a w hi
  · rw [hzeq]
    exact transformedWeights_at_start y₀ a w
  · rw [hfrac, div_pos_iff_of_pos_right hd]
  · rw [hfrac, div_eq_zero_iff]
    simp [hd.ne']
  · rw [hfrac, div_lt_iff₀ hd, zero_mul]
  · intro i
    rw [hy₁]
    exact transformed_price hs hη i
  · intro v
    rw [hy₁]
    exact residual_transfer hs hη v

section SubsetFamily
variable [DecidableEq ι]

/-- The manuscript's lowering vector A_S, with arbitrary coordinate widths. -/
def lowering (d : ι → ℝ) (S : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => if i ∈ S then d i else 0)

def subsetVertex (d : ι → ℝ) (S : Finset ι) : EuclideanSpace ℝ ι := ones - lowering d S

omit [Fintype ι] in
@[simp] theorem lowering_empty (d : ι → ℝ) : lowering d ∅ = 0 := by
  ext i
  simp [lowering]

omit [Fintype ι] in
@[simp] theorem subsetVertex_empty (d : ι → ℝ) : subsetVertex d ∅ = ones := by
  simp [subsetVertex]

/-- Lemma `lem:transfer` for exactly a finite family of subsets containing
the empty set. The star embedding realizes the printed I+J inner product. -/
theorem subset_family_transfer (d : ι → ℝ) (C : Finset (Finset ι)) (hC : ∅ ∈ C)
    (hlin : LinearIndependent ℝ (fun S : {S : C // S.val ≠ ∅} => lowering d S.val.val))
    (y₀ y₁ : EuclideanSpace ℝ ι) (w z : C → ℝ)
    (hws : ∑ S, w S = 1) (hzs : ∑ S, z S = 1)
    (hw : ∑ S, w S • subsetVertex d S.val = y₀)
    (hz : ∑ S, z S • subsetVertex d S.val = y₁)
    (hmin₀ : ∀ v ∈ affineSpan ℝ (Set.range (fun S : C => subsetVertex d S.val)), ‖y₀‖ ≤ ‖v‖)
    (hmin₁ : ∀ v ∈ affineSpan ℝ (Set.range (fun S : C => embedding (subsetVertex d S.val))),
      ‖embedding y₁‖ ≤ ‖v‖) :
    ‖y₀‖ ^ 2 < (Fintype.card ι : ℝ) + 1 ∧
    1 ≤ factor y₀ ∧
    y₁ = factor y₀ • y₀ + (1 - factor y₀) • ones ∧
    (∀ S : C, S.val ≠ ∅ → z S = factor y₀ * w S) ∧
    z ⟨∅, hC⟩ = 1 - factor y₀ * (1 - w ⟨∅, hC⟩) ∧
    z ⟨∅, hC⟩ = (((Fintype.card ι : ℝ) + 1) * w ⟨∅, hC⟩ - ‖y₀‖ ^ 2) /
      ((Fintype.card ι : ℝ) + 1 - ‖y₀‖ ^ 2) ∧
    (0 < z ⟨∅, hC⟩ ↔ 0 < ((Fintype.card ι : ℝ) + 1) * w ⟨∅, hC⟩ - ‖y₀‖ ^ 2) ∧
    (z ⟨∅, hC⟩ = 0 ↔ ((Fintype.card ι : ℝ) + 1) * w ⟨∅, hC⟩ - ‖y₀‖ ^ 2 = 0) ∧
    (z ⟨∅, hC⟩ < 0 ↔ ((Fintype.card ι : ℝ) + 1) * w ⟨∅, hC⟩ - ‖y₀‖ ^ 2 < 0) ∧
    (∀ i, y₁ i + total y₁ = factor y₀ * y₀ i) ∧
    (∀ T : Finset ι, inner ℝ (embedding (lowering d T)) (embedding y₁) =
      factor y₀ * inner ℝ (lowering d T) y₀) := by
  let p : C → EuclideanSpace ℝ ι := fun S => subsetVertex d S.val
  let a : C := ⟨∅, hC⟩
  have ha : p a = ones := subsetVertex_empty d
  let key : {S : C // S ≠ a} → {S : C // S.val ≠ ∅} := fun S =>
    ⟨S.val, fun h => S.property (Subtype.ext h)⟩
  have hkey : Function.Injective key := by
    intro S T h
    apply Subtype.ext
    exact congrArg (fun x : {S : C // S.val ≠ ∅} => x.val) h
  have hlin' : LinearIndependent ℝ (fun S : {S : C // S ≠ a} => ones - p S.val) := by
    convert hlin.comp key hkey using 1
    funext S
    exact sub_sub_cancel _ _
  obtain ⟨hη, hf, hy, haway, hstart, hfrac, hpos, hzero, hneg, hprice, hres⟩ :=
    rank_one_transfer p a ha hlin' y₀ y₁ w z hws hzs hw hz hmin₀ hmin₁
  refine ⟨hη, hf, hy, ?_, hstart, hfrac, hpos, hzero, hneg, hprice, ?_⟩
  · intro S hS
    exact haway S (fun h => hS (congrArg Subtype.val h))
  · intro T
    exact hres (lowering d T)

end SubsetFamily
end
end SPLP.Star
