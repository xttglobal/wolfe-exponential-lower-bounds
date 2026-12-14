/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.NegativePairMajor
import SPLP.SimplexStartEntering

namespace SPLP.Simplex
noncomputable section

def firstPairPoint (k : ℕ) (j : Fin k) (t : Fin 3) :=
  NegativePair.point (startVertex k j t) (startVertex k j (startPartner t))

theorem first_pair_negative (k : ℕ) (j : Fin k) (t : Fin 3) :
    inner ℝ (startVertex k j t) (startVertex k j (startPartner t))<0 := by
  rw [real_inner_comm]
  exact start_partner_inner_negative k j t

/-- A genuine legal first major cycle exists from every level vertex;
its sole projection has two positive coefficients. -/
theorem wolfe_first_pair_exists (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    WolfeMajorCycle o {startVertex k j t} (startVertex k j t)
      {startVertex k j t,startVertex k j (startPartner t)} (firstPairPoint k j t) 1 :=
  negative_pair_major_exists (wolfe_level_start_entering k j t ho).1 (first_pair_negative k j t)

/-- Every legal first correction has the same completed pair and point,
with one projection and no deletion; arbitrary internal labels are allowed. -/
theorem wolfe_first_pair_unique (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o)
    {C : Set (EuclideanSpace ℝ (Option (Coord k)))} {y : EuclideanSpace ℝ (Option (Coord k))} {n : ℕ}
    (run : WolfeMajorCycle o {startVertex k j t} (startVertex k j t) C y n) :
    C={startVertex k j t,startVertex k j (startPartner t)} ∧ y=firstPairPoint k j t ∧ n=1 :=
  negative_pair_major_unique (wolfe_level_start_entering k j t ho).1 (first_pair_negative k j t) run

theorem wolfe_level_prefix_first (k : ℕ) (j : Fin k) (t : Fin 3)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) {N : ℕ}
    (run : WolfePrefix o (startVertex k j t) N) (hN : 0<N) :
    run.corral 1={startVertex k j t,startVertex k j (startPartner t)} ∧
      run.point 1=firstPairPoint k j t ∧ run.minorCount 0=1 := by
  have h := run.step 0 hN
  rw [run.initial_corral,run.initial] at h
  exact wolfe_first_pair_unique k j t ho h

/-- The reversed base/anchor first pair likewise accepts one projection. -/
theorem wolfe_base_first_pair (k : ℕ)
    {o : EuclideanSpace ℝ (Option (Coord k)) → EuclideanSpace ℝ (Option (Coord k))}
    (ho : IsVertexLinopt (wolfeVertices k) o) :
    WolfeMajorCycle o {wolfeVertices k (some none)} (wolfeVertices k (some none))
      {wolfeVertices k (some none),wolfeVertices k none}
      (NegativePair.point (wolfeVertices k (some none)) (wolfeVertices k none)) 1 := by
  apply negative_pair_major_exists (wolfe_base_start_enters_anchor k ho)
  rw [real_inner_comm,wolfe_anchor_inner_nonanchor]
  linarith [anchorRadius_weight_gt_two k none]

end
end SPLP.Simplex
