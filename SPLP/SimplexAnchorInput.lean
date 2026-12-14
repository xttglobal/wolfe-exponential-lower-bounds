/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.AnchorInputBounds
import SPLP.SimplexWeightGap

namespace SPLP.Simplex
noncomputable section

def clearedColumn (k : ℕ) (i : Option (Coord k)) (j : Coord k) : ℤ :=
  Classical.choose (lifted_vertices_denominator k i j)

def clearedTarget (k : ℕ) (i : Option (Coord k)) : ℤ :=
  Classical.choose (lifted_target_denominator k i)

theorem clearedColumn_eq (k : ℕ) (i : Option (Coord k)) (j : Coord k) :
    (clearedColumn k i j : ℝ) = (inputDenom k : ℝ) * Lift.column (vertices k j) i :=
  Classical.choose_spec (lifted_vertices_denominator k i j)

theorem clearedTarget_eq (k : ℕ) (i : Option (Coord k)) :
    (clearedTarget k i : ℝ) = (inputDenom k : ℝ) * Lift.target (ι := Coord k) i :=
  Classical.choose_spec (lifted_target_denominator k i)

/-- Exactly the maximum of one and all cleared input magnitudes; this is
not the larger convenient upper bound `inputHeight`. -/
def anchorHeight (k : ℕ) : ℕ := max 1
  (max (Finset.univ.sup (fun ij : Option (Coord k) × Coord k => (clearedColumn k ij.1 ij.2).natAbs))
    (Finset.univ.sup (fun i => (clearedTarget k i).natAbs)))

theorem anchorHeight_one_le (k : ℕ) : 1 ≤ anchorHeight k := le_max_left _ _

theorem clearedColumn_le (k : ℕ) (i : Option (Coord k)) (j : Coord k) :
    (clearedColumn k i j).natAbs ≤ anchorHeight k := by
  exact (Finset.le_sup (f := fun ij : Option (Coord k) × Coord k =>
    (clearedColumn k ij.1 ij.2).natAbs) (Finset.mem_univ (i,j))).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem clearedTarget_le (k : ℕ) (i : Option (Coord k)) :
    (clearedTarget k i).natAbs ≤ anchorHeight k := by
  exact (Finset.le_sup (f := fun i => (clearedTarget k i).natAbs) (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

theorem anchorHeight_le_iff (k : ℕ) (H : ℕ) : anchorHeight k ≤ H ↔
    1 ≤ H ∧ (∀ i j, (clearedColumn k i j).natAbs ≤ H) ∧
      (∀ i, (clearedTarget k i).natAbs ≤ H) := by
  simp [anchorHeight, Finset.sup_le_iff, Prod.forall]

theorem anchorHeight_le_inputHeight (k : ℕ) : anchorHeight k ≤ inputHeight k := by
  obtain ⟨M,t,hM,ht⟩ := simplex_common_integer_input k
  apply (anchorHeight_le_iff k _).mpr
  refine ⟨inputHeight_pos k, ?_, ?_⟩
  · intro i j
    have he : clearedColumn k i j = M i j := by
      apply Int.cast_injective (α := ℝ)
      exact (clearedColumn_eq k i j).trans (hM i j).2.symm
    rw [he]
    exact (hM i j).1
  · intro i
    have he : clearedTarget k i = t i := by
      apply Int.cast_injective (α := ℝ)
      exact (clearedTarget_eq k i).trans (ht i).2.symm
    rw [he]
    exact (ht i).1

def anchorMinWeight (k : ℕ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (nnlsWeight k)

theorem anchorMinWeight_pos (k : ℕ) : 0 < anchorMinWeight k := by
  simp only [anchorMinWeight, Finset.lt_inf'_iff]
  exact fun i _ => nnlsWeight_pos k i

theorem anchorMinWeight_le (k : ℕ) (i : Coord k) : anchorMinWeight k ≤ nnlsWeight k i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem anchorMinWeight_attained (k : ℕ) : ∃ i : Coord k, anchorMinWeight k = nnlsWeight k i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty (nnlsWeight k)
  exact ⟨i,hi⟩

theorem anchorMinWeight_lower (k : ℕ) : (2/5 : ℝ) * eta k ≤ anchorMinWeight k := by
  apply Finset.le_inf'
  intro i _
  exact nnlsWeight_lower k i

def anchorMinorBound (k : ℕ) : ℝ :=
  (3*k+1).factorial * ((3*k+2) * (anchorHeight k : ℝ)^2)^(3*k+1)

def anchorCoefficientBound (k : ℕ) : ℝ := anchorMinorBound k / anchorMinWeight k

/-- The radius is the literal radius in equation (radius). -/
def anchorRadius (k : ℕ) : ℝ := 2 * (1 + (3*k+1) * anchorCoefficientBound k)

def wolfeVertices (k : ℕ) : Option (Coord k) → EuclideanSpace ℝ (Option (Coord k)) :=
  Anchor.vertices (nnlsColumns k) Lift.target (anchorRadius k)

theorem anchorCoefficientBound_nonneg (k : ℕ) : 0 ≤ anchorCoefficientBound k := by
  unfold anchorCoefficientBound anchorMinorBound
  exact div_nonneg (by positivity) (anchorMinWeight_pos k).le

theorem anchorRadius_pos (k : ℕ) : 0 < anchorRadius k := by
  unfold anchorRadius
  have h := anchorCoefficientBound_nonneg k
  positivity

theorem anchorRadius_eq (k : ℕ) : anchorRadius k =
    2 * (1 + Fintype.card (Coord k) * anchorCoefficientBound k) := by
  rw [coord_card]
  push_cast
  rfl

theorem anchor_projection_bound (k : ℕ) (A : Finset (Coord k)) (z : Coord k → ℝ)
    (hz : LeastSquaresProjectionOn (nnlsColumns k) Lift.target A z) :
    ∀ i ∈ A, |z i| ≤ anchorCoefficientBound k := by
  have hint : ∃ M : Matrix (Option (Coord k)) (Coord k) ℤ, ∃ t : Option (Coord k) → ℤ,
      (∀ i j, |(M i j : ℝ)| ≤ (anchorHeight k : ℝ) ∧
        (M i j : ℝ) = (inputDenom k : ℝ) * Lift.column (vertices k j) i) ∧
      (∀ i, |(t i : ℝ)| ≤ (anchorHeight k : ℝ) ∧
        (t i : ℝ) = (inputDenom k : ℝ) * Lift.target (ι := Coord k) i) := by
    refine ⟨clearedColumn k, clearedTarget k, ?_, ?_⟩
    · intro i j
      refine ⟨?_,clearedColumn_eq k i j⟩
      have h : ((clearedColumn k i j).natAbs : ℝ) ≤ anchorHeight k := by exact_mod_cast clearedColumn_le k i j
      simpa only [Nat.cast_natAbs, Int.cast_abs] using h
    · intro i
      refine ⟨?_,clearedTarget_eq k i⟩
      have h : ((clearedTarget k i).natAbs : ℝ) ≤ anchorHeight k := by exact_mod_cast clearedTarget_le k i
      simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  have h := Anchor.scaled_projection_bound (Lift.column ∘ vertices k) Lift.target
    (inputDenom_pos k) (by exact_mod_cast anchorHeight_one_le k)
    (Lift.columns_independent _ (vertices_linearIndependent k).affineIndependent) hint
    (nnlsWeight k) (anchorMinWeight_pos k) (anchorMinWeight_le k) A z hz
  have hm : Fintype.card (Option (Coord k)) = 3*k+2 := by rw [Fintype.card_option,coord_card]
  simpa only [coord_card,hm,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    anchorCoefficientBound,anchorMinorBound] using h

theorem anchor_mass_half (k : ℕ) (A : Finset (Coord k)) (w : Coord k → ℝ)
    (hw : ∀ i ∈ A, |w i| ≤ anchorCoefficientBound k) :
    1/2 < Anchor.weights (anchorRadius k) A w none :=
  Anchor.anchor_half (anchorCoefficientBound_nonneg k) _ (anchorRadius_eq k)
    A (Finset.card_le_univ A) w hw

end
end SPLP.Simplex
