/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.SimplexPaddedPrices
import SPLP.SimplexReplayWarm

namespace SPLP.Simplex
noncomputable section

/-- Every negative old price at an actual affine projection is strictly
below every new-level price. This applies before every old major update,
independently of which old corral or deletion history produced it. -/
theorem padded_negative_below_new (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (ha : AffineProjectionOn (vertices k) A a) (i : Coord k)
    (hi : nnlsPrice k (weightedPoint (vertices k) A a) i<0) (t : Fin 3) :
    nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) (padIndex k i)<
      nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) (some (Fin.last k,t)) := by
  have hA : A.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ha.1];norm_num)
  have hp := canonicalNNLSWeights_projection (vertices k) (nnlsWeight k) (nnlsWeight_pos k) A a ha
  have hneg : nnlsGradient (nnlsColumns k) Lift.target A
      (canonicalNNLSWeights (vertices k) (nnlsWeight k) A a) i<0 := by
    rwa [canonical_old_gradient k A a ha.1]
  have hgap := weighted_negative_gradient_separation k A hA _ hp i hneg
  rw [canonical_old_gradient k A a ha.1] at hgap
  have hnew := (abs_le.mp (padded_new_price_bound k (weightedPoint (vertices k) A a) t)).1
  rw [padded_old_price]
  linarith

/-- A minimum old negative gradient remains a full-input minimum, with
strict exclusion of all three new-level labels. Old entering ties are
preserved exactly. -/
theorem padded_min_entering (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (ha : AffineProjectionOn (vertices k) A a) (i : Coord k)
    (hi : nnlsPrice k (weightedPoint (vertices k) A a) i<0)
    (hmin : ∀ j,nnlsPrice k (weightedPoint (vertices k) A a) i ≤
      nnlsPrice k (weightedPoint (vertices k) A a) j) :
    nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) (padIndex k i)<0 ∧
    ∀ j,nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) (padIndex k i) ≤
      nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) j := by
  refine ⟨by rwa [padded_old_price],?_⟩
  intro j
  rcases coord_old_or_new k j with ⟨l,rfl⟩ | rfl | rfl | rfl
  · rw [padded_old_price,padded_old_price]
    exact hmin l
  · exact (padded_negative_below_new k A a ha i hi 0).le
  · exact (padded_negative_below_new k A a ha i hi 1).le
  · exact (padded_negative_below_new k A a ha i hi 2).le

/-- Conversely, while any old negative price remains, the actual full
minimum must select an old label and satisfy the old minimum rule. -/
theorem padded_entering_old (k : ℕ) (A : Finset (Coord k)) (a : Coord k → ℝ)
    (ha : AffineProjectionOn (vertices k) A a)
    (hnegative : ∃ i,nnlsPrice k (weightedPoint (vertices k) A a) i<0)
    (j : Coord (k+1))
    (hmin : ∀ l,nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) j ≤
      nnlsPrice (k+1) (pad k (weightedPoint (vertices k) A a)) l) :
    ∃ i : Coord k,j=padIndex k i ∧ nnlsPrice k (weightedPoint (vertices k) A a) i<0 ∧
      ∀ l,nnlsPrice k (weightedPoint (vertices k) A a) i ≤
        nnlsPrice k (weightedPoint (vertices k) A a) l := by
  obtain ⟨i,hi⟩ := hnegative
  rcases coord_old_or_new k j with ⟨l,rfl⟩ | rfl | rfl | rfl
  · have hle := hmin (padIndex k i)
    rw [padded_old_price,padded_old_price] at hle
    refine ⟨l,rfl,hle.trans_lt hi,?_⟩
    intro t
    have hh := hmin (padIndex k t)
    rwa [padded_old_price,padded_old_price] at hh
  · exact (not_lt_of_ge (hmin (padIndex k i)) (padded_negative_below_new k A a ha i hi 0)).elim
  · exact (not_lt_of_ge (hmin (padIndex k i)) (padded_negative_below_new k A a ha i hi 1)).elim
  · exact (not_lt_of_ge (hmin (padIndex k i)) (padded_negative_below_new k A a ha i hi 2)).elim

end
end SPLP.Simplex
